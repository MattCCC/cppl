#include "target.hpp"

#include "arguments.hpp"
#include "cppl/clang/bridge.hpp"
#include "cppl/driver/options.hpp"
#include "cppl/driver/process.hpp"
#include "cppl/driver/scratch.hpp"
#include "cppl/frontend/token.hpp"
#include "floating_target.hpp"

#include <algorithm>
#include <array>
#include <cstddef>
#include <cstdint>
#include <cstdlib>
#include <expected>
#include <filesystem>
#include <fstream>
#include <ios>
#include <iterator>
#include <optional>
#include <string>
#include <string_view>
#include <utility>
#include <vector>

namespace cppl::driver::detail {

namespace {

// The most a Clang answer to one question is read of. A macro dump of one
// standard header is a few hundred KiB; anything larger is not an answer to the
// question asked.
constexpr std::size_t kMaxAnswerBytes = std::size_t{4} << 20U;

// The longest triple believed. Clang's are a few dozen bytes.
constexpr std::size_t kMaxTripleBytes = 256;

} // namespace

std::optional<std::string> read_answer(const std::filesystem::path& path) {
    std::ifstream stream(path, std::ios::binary);
    if (!stream) {
        return std::nullopt;
    }
    std::string text(kMaxAnswerBytes + 1, '\0');
    stream.read(text.data(), static_cast<std::streamsize>(text.size()));
    if (stream.bad()) {
        return std::nullopt;
    }
    text.resize(static_cast<std::size_t>(stream.gcount()));
    if (text.size() > kMaxAnswerBytes) {
        return std::nullopt;
    }
    return text;
}

namespace {

// The single line a `-print-*` question is answered with, or nothing when the
// answer is not one plain triple.
std::optional<std::string> triple_answer(const std::optional<std::string>& answer) {
    if (!answer.has_value()) {
        return std::nullopt;
    }
    std::string triple = *answer;
    while (!triple.empty() && (triple.back() == '\n' || triple.back() == '\r' || triple.back() == ' ')) {
        triple.pop_back();
    }
    const bool plain = std::ranges::all_of(triple, [](char character) {
        return (character >= 'a' && character <= 'z') || (character >= 'A' && character <= 'Z') ||
               (character >= '0' && character <= '9') || character == '-' || character == '_' || character == '.';
    });
    if (triple.empty() || triple.size() > kMaxTripleBytes || !plain) {
        return std::nullopt;
    }
    return triple;
}

// The configuration files a driver's `--version` says it read, in order.
std::vector<std::string> configuration_files(std::string_view version) {
    constexpr std::string_view kPrefix = "Configuration file: ";
    std::vector<std::string> files;
    std::size_t start = 0;
    while (start < version.size()) {
        std::size_t end = version.find('\n', start);
        if (end == std::string_view::npos) {
            end = version.size();
        }
        std::string_view line = version.substr(start, end - start);
        if (line.ends_with('\r')) {
            line.remove_suffix(1);
        }
        if (line.starts_with(kPrefix)) {
            files.emplace_back(line.substr(kPrefix.size()));
        }
        start = end + 1;
    }
    return files;
}

// The standards Clang names by `__cplusplus`, with the name `-std=` gives each.
// A value not here is no mode this compiler knows the meaning of.
constexpr auto kStandards = std::to_array<std::pair<std::uint32_t, std::string_view>>({
    {199711, "98"},
    {201103, "11"},
    {201402, "14"},
    {201703, "17"},
    {202002, "20"},
    {202302, "23"},
    {202400, "2c"},
});

std::string_view standard_name(std::uint32_t standard) {
    const auto found = std::ranges::find(kStandards, standard, &std::pair<std::uint32_t, std::string_view>::first);
    return found == kStandards.end() ? std::string_view{} : found->second;
}

// Whether `argument` asks for a dependency file or a compilation-database
// entry: something written beside the answer, which a question must not do.
bool writes_beside(std::string_view argument) {
    return argument.starts_with("-M");
}

// `arguments` without any that writes beside the answer, each left out with
// its values, so no other option takes one.
std::vector<std::string> asking_only(const std::vector<std::string>& arguments) {
    std::vector<std::string> asked;
    for (std::size_t index = 0; index < arguments.size();) {
        const std::size_t end = std::min(arguments.size(), index + 1 + separate_values(arguments[index]));
        if (!writes_beside(arguments[index])) {
            asked.insert(asked.end(), arguments.begin() + static_cast<std::ptrdiff_t>(index),
                         arguments.begin() + static_cast<std::ptrdiff_t>(end));
        }
        index = end;
    }
    return asked;
}

// The arguments of each compile job (`"-cc1"`) a `clang -###` listing shows, in
// order, each argument as the listing quotes it: in double quotes, a quote or
// backslash inside escaped by a backslash.
std::vector<std::vector<std::string>> compile_jobs(std::string_view listing) {
    std::vector<std::vector<std::string>> jobs;
    std::size_t start = 0;
    while (start < listing.size()) {
        std::size_t end = listing.find('\n', start);
        if (end == std::string_view::npos) {
            end = listing.size();
        }
        const std::string_view line = listing.substr(start, end - start);
        start = end + 1;
        if (line.find("\"-cc1\"") == std::string_view::npos) {
            continue;
        }
        std::vector<std::string> job;
        for (std::size_t index = 0; index < line.size(); ++index) {
            if (line[index] != '"') {
                continue;
            }
            std::string argument;
            for (++index; index < line.size() && line[index] != '"'; ++index) {
                if (line[index] == '\\' && index + 1 < line.size()) {
                    ++index;
                }
                argument.push_back(line[index]);
            }
            job.push_back(std::move(argument));
        }
        jobs.push_back(std::move(job));
    }
    return jobs;
}

// The compile jobs Clang runs for a unit of `language` under `arguments`: one,
// or one for each architecture they name and each stage they have it save.
// None when it cannot be asked.
std::vector<std::vector<std::string>> asked_jobs(const std::string& clang, const std::vector<std::string>& arguments,
                                                 Language language, const std::string& action) {
    const ScratchDirectory scratch;
    const auto probe = scratch.path() / (language == Language::ObjectiveCpp ? "mode.mm" : "mode.cpp");
    if (scratch.path().empty() || !write_scratch_file(probe, ""))
        return {};
    // An input or an option that only a link reads is unused here, which fails
    // the question where the arguments make that warning an error.
    std::vector<std::string> asked = asking_only(arguments);
    asked.insert(asked.end(), {"-Qunused-arguments", "-x", source_type(language), action, "-###", probe.string()});
    const auto listed = scratch.path() / "mode.jobs";
    const ProcessResult result = run_capturing_stderr(clang, asked, listed);
    const auto listing =
        result.started && !result.signaled && result.exit_code == 0 ? read_answer(listed) : std::nullopt;
    return listing ? compile_jobs(*listing) : std::vector<std::vector<std::string>>{};
}

// `jobs` where they compile one program once: a single job, or the stages that
// `-save-temps` and `-fembed-bitcode` split it into, each of which reads what
// the one before it wrote. None where the program is compiled several times,
// for each of the architectures named or for a device beside the host: the
// first of those must never be read as the entire compile.
std::vector<std::vector<std::string>> one_compile(std::vector<std::vector<std::string>> jobs) {
    for (std::size_t stage = 1; stage < jobs.size(); ++stage) {
        const std::vector<std::string>& before = jobs[stage - 1];
        const auto output = std::ranges::find(before, "-o");
        if (output == before.end() || std::next(output) == before.end() || *std::next(output) != jobs[stage].back())
            return {};
    }
    return jobs;
}

// Whether a compile-job option sets Objective-C, block or exception semantics:
// the runtime, ARC and its exceptions, weak references, dispatch, literals and
// every other Objective-C option, blocks, and C++ exceptions.
bool objective_c_option(std::string_view option) {
    return option.starts_with("-fobjc-") || option.starts_with("-fno-objc-") || option.starts_with("-fblocks") ||
           option == "-fno-blocks" || option == "-fexceptions" || option == "-fcxx-exceptions" ||
           option.starts_with("-fconstant-string-class") || option.starts_with("-fconstant-cfstrings") ||
           option.starts_with("-fconstant-nsnumber-literals") || option.starts_with("-fconstant-nsarray-literals") ||
           option.starts_with("-fconstant-nsdictionary-literals");
}

std::vector<std::string> objective_c_options(const std::vector<std::string>& job) {
    std::vector<std::string> options;
    std::ranges::copy_if(job, std::back_inserter(options), objective_c_option);
    return options;
}

// The runtimes this compiler identifies, by the kind `-fobjc-runtime=` names
// before its version: Apple's, on each of its platforms, and the GNU runtimes,
// GCC's and GNUstep's.
constexpr auto kRuntimes = std::to_array<std::string_view>({"macosx", "ios", "watchos", "gcc", "gnustep"});

// The kind of runtime a `-fobjc-runtime=` value names: what precedes the
// first `-` a digit follows, or the whole value.
std::string_view runtime_kind(std::string_view runtime) {
    for (std::size_t index = 0; index + 1 < runtime.size(); ++index) {
        if (runtime[index] == '-' && runtime[index + 1] >= '0' && runtime[index + 1] <= '9') {
            return runtime.substr(0, index);
        }
    }
    return runtime;
}

} // namespace

std::string LanguageMode::name() const {
    return (gnu ? "gnu++" : "c++") + std::string(standard_name(standard));
}

std::string LanguageMode::identity() const {
    std::string mode = objective_c.empty() ? name() : "objective-c++ " + name() + " " + objective_c;
    if (!rtti)
        mode += " -fno-rtti";
    if (!exceptions)
        mode += " -fno-exceptions";
    return mode;
}

std::expected<std::string, std::string> objective_c_semantics(const std::string& clang,
                                                              const std::vector<std::string>& arguments) {
    const auto jobs = one_compile(asked_jobs(clang, arguments, Language::ObjectiveCpp, "-fsyntax-only"));
    const std::vector<std::string> options =
        jobs.empty() ? std::vector<std::string>{} : objective_c_options(jobs.front());
    // With `-save-temps` one job preprocesses the source and one reads what it
    // wrote. The semantics are those of the compile where both have them.
    if (jobs.empty() ||
        std::ranges::any_of(jobs, [&](const auto& job) { return objective_c_options(job) != options; })) {
        return std::unexpected("the Clang driver '" + clang +
                               "' could not be asked which Objective-C semantics it compiles the program with");
    }
    std::string semantics;
    std::optional<std::string_view> runtime;
    for (const std::string& option : options) {
        if (option.starts_with("-fobjc-runtime=")) {
            runtime = std::string_view(option).substr(std::string_view("-fobjc-runtime=").size());
        }
        semantics += semantics.empty() ? option : " " + option;
    }
    if (!runtime.has_value()) {
        return std::unexpected("the Clang driver '" + clang +
                               "' names no Objective-C runtime for the program, so what is established for it could "
                               "not be told from what is established for another (RFC 0032 CLI-020)");
    }
    if (std::ranges::find(kRuntimes, runtime_kind(*runtime)) == kRuntimes.end()) {
        return std::unexpected("the Objective-C runtime '" + std::string(*runtime) +
                               "' the program is compiled for is not one this compiler identifies (Apple's, GCC's or "
                               "GNUstep's), so what is established for it could not be told from what is "
                               "established for another (RFC 0032 CLI-020)");
    }
    return semantics;
}

std::optional<std::string> defined_value(std::string_view dump, std::string_view name) {
    const std::string wanted = "#define " + std::string(name) + " ";
    const std::string bare = "#define " + std::string(name);
    std::size_t start = 0;
    while (start < dump.size()) {
        std::size_t end = dump.find('\n', start);
        if (end == std::string_view::npos) {
            end = dump.size();
        }
        std::string_view line = dump.substr(start, end - start);
        if (line.ends_with('\r')) {
            line.remove_suffix(1);
        }
        if (line.starts_with(wanted)) {
            return std::string(line.substr(wanted.size()));
        }
        if (line == bare) {
            return std::string{};
        }
        start = end + 1;
    }
    return std::nullopt;
}

std::optional<LanguageMode> language_of(std::string_view dump) {
    const std::optional<std::string> value = defined_value(dump, "__cplusplus");
    if (!value.has_value() || value->size() != 7 || !value->ends_with('L')) {
        return std::nullopt;
    }
    std::uint32_t standard = 0;
    for (const char digit : std::string_view(*value).substr(0, 6)) {
        if (digit < '0' || digit > '9') {
            return std::nullopt;
        }
        standard = (standard * 10) + static_cast<std::uint32_t>(digit - '0');
    }
    if (standard_name(standard).empty()) {
        return std::nullopt;
    }
    LanguageMode mode;
    mode.standard = standard;
    mode.gnu = !defined_value(dump, "__STRICT_ANSI__").has_value();
    mode.rtti = defined_value(dump, "__cppl_probe_rtti") == "1";
    mode.exceptions = defined_value(dump, "__cppl_probe_exceptions") == "1";
    return mode;
}

std::optional<clangbridge::WideCharacter> wide_character_of(std::string_view dump) {
    const std::optional<std::string> width = defined_value(dump, "__WCHAR_WIDTH__");
    if (!width.has_value() || (*width != "8" && *width != "16" && *width != "32" && *width != "64")) {
        return std::nullopt;
    }
    clangbridge::WideCharacter wide;
    wide.width = static_cast<std::uint16_t>(std::stoi(*width));
    wide.is_signed = !defined_value(dump, "__WCHAR_UNSIGNED__").has_value();
    return wide;
}

std::uint16_t int_width_of(std::string_view dump) {
    const std::optional<std::string> width = defined_value(dump, "__INT_WIDTH__");
    return width == "16" ? 16 : width == "32" ? 32 : width == "64" ? 64 : 0;
}

std::expected<std::string, std::string> predefined_macros(const std::string& clang,
                                                          const std::vector<std::string>& arguments,
                                                          Language language) {
    const ScratchDirectory scratch;
    const std::filesystem::path probe = scratch.path() / "mode.cpp";
    // Ask the frontend itself. Callers can define or remove __GXX_RTTI
    // and __EXCEPTIONS. Reset the probes after all forced includes and
    // command-line definitions (TUBOUND-005, COMPAT-EXC-001).
    constexpr auto feature = "#undef __cppl_probe_rtti\n"
                             "#if __has_feature(cxx_rtti)\n"
                             "#define __cppl_probe_rtti 1\n"
                             "#else\n#define __cppl_probe_rtti 0\n#endif\n"
                             "#undef __cppl_probe_exceptions\n"
                             "#if __has_feature(cxx_exceptions)\n"
                             "#define __cppl_probe_exceptions 1\n"
                             "#else\n#define __cppl_probe_exceptions 0\n#endif\n";
    if (scratch.path().empty() || !write_scratch_file(probe, feature)) {
        return std::unexpected("could not create a file to ask the Clang driver for its language mode");
    }
    std::vector<std::string> asked = asking_only(arguments);
    // No warning the arguments enable fails the question, except one: a
    // `__cplusplus` the arguments or a configuration file define anew would
    // name a mode Clang does not compile in.
    asked.insert(asked.end(), {"-Wno-everything", "-Werror=builtin-macro-redefined", "-x", source_type(language), "-E",
                               "-dM", probe.string()});
    std::optional<std::string> dump = ask_driver(clang, asked, scratch.path() / "mode.macros");
    if (!dump.has_value()) {
        return std::unexpected("the Clang driver '" + clang +
                               "' could not be asked which C++ language mode it compiles the program in");
    }
    const auto rtti = defined_value(*dump, "__cppl_probe_rtti");
    if (rtti != "0" && rtti != "1")
        return std::unexpected("could not establish the Clang driver's RTTI mode");
    const auto exceptions = defined_value(*dump, "__cppl_probe_exceptions");
    if (exceptions != "0" && exceptions != "1")
        return std::unexpected("could not establish the Clang driver's C++ exception mode");
    return std::move(*dump);
}

std::expected<std::string, std::string> unit_macros(const std::string& clang, const std::vector<std::string>& arguments,
                                                    const std::string& type, const std::string& path) {
    const ScratchDirectory scratch;
    if (scratch.path().empty()) {
        return std::unexpected("could not create a directory to ask the Clang driver what '" + path + "' defines");
    }
    std::vector<std::string> asked = asking_only(arguments);
    asked.insert(asked.end(), {"-Wno-everything", "-Werror=builtin-macro-redefined", "-x", type, "-E", "-dM", path});
    std::optional<std::string> dump = ask_driver(clang, asked, scratch.path() / "unit.macros");
    if (!dump.has_value()) {
        return std::unexpected("the Clang driver '" + clang + "' could not be asked what '" + path +
                               "' defines once preprocessed");
    }
    return std::move(*dump);
}

std::expected<LanguageMode, std::string> language_mode(const std::string& clang,
                                                       const std::vector<std::string>& arguments, Language language) {
    const std::expected<std::string, std::string> dump = predefined_macros(clang, arguments, language);
    if (!dump.has_value()) {
        return std::unexpected(dump.error());
    }
    std::optional<LanguageMode> mode = language_of(*dump);
    if (!mode.has_value()) {
        const std::optional<std::string> value = defined_value(*dump, "__cplusplus");
        return std::unexpected("the Clang driver '" + clang +
                               "' compiles in a language mode this compiler does not "
                               "know the meaning of (__cplusplus " +
                               (value.has_value() ? *value : std::string("undefined")) + ")");
    }
    if (language == Language::ObjectiveCpp) {
        std::expected<std::string, std::string> semantics = objective_c_semantics(clang, arguments);
        if (!semantics.has_value()) {
            return std::unexpected(semantics.error());
        }
        mode->objective_c = std::move(*semantics);
    }
    return *mode;
}

std::string first_line(std::string_view text) {
    const std::size_t end = text.find_first_of("\r\n");
    std::string line(text.substr(0, end));
    while (!line.empty() && line.back() == ' ') {
        line.pop_back();
    }
    return line;
}

std::optional<std::string> ask_driver(const std::string& clang, const std::vector<std::string>& arguments,
                                      const std::filesystem::path& answer) {
    const ProcessResult result = run_capturing_stdout(clang, arguments, answer);
    if (!result.started || result.signaled || result.exit_code != 0) {
        return std::nullopt;
    }
    return read_answer(answer);
}

namespace {

// The target a compile job names, where it names one alone.
std::optional<std::string> job_triple(const std::vector<std::string>& job) {
    if (job.size() < 4 || job[1] != "-cc1" || job[2] != "-triple" || std::ranges::count(job, "-triple") != 1)
        return std::nullopt;
    return triple_answer(job[3]);
}

// The Apple deployment target of a unit's compile, which each stage of it names.
std::expected<std::string, std::string> apple_deployment(const std::vector<std::vector<std::string>>& stages) {
    // Clang 22 prints e.g. arm64-apple-macos12.0 for both triple queries,
    // but cc1 and libclang use arm64-apple-macosx12.0.0. Do not normalize
    // strings locally or drop a deployment version or simulator suffix.
    const std::optional<std::string> target = stages.empty() ? std::nullopt : job_triple(stages.front());
    if (target && target->contains("-apple-") &&
        std::ranges::all_of(stages, [&](const auto& stage) { return job_triple(stage) == target; }))
        return *target;
    return std::unexpected("could not identify a single Apple deployment target in the Clang compile job");
}

// These switches affect parameter passing or the representation of objects
// exchanged between units. Preserve order and argument boundaries, including
// the values of separate options. Driver aliases and configuration files
// have already been resolved by Clang.
std::optional<std::string> job_abi(const std::vector<std::string>& job, bool machine_only = false) {
    constexpr auto separate =
        std::to_array<std::string_view>({"-target-abi", "-mfloat-abi", "-mregparm", "-target-cpu", "-target-feature"});
    constexpr auto joined = std::to_array<std::string_view>(
        {"-fdefault-calling-conv=", "-fc++-abi=", "-fclang-abi-compat=", "-fpack-struct=", "-fwchar-type=",
         "-fmax-type-align=", "-fms-compatibility-version=", "-fnew-alignment=", "-fabi-compat-version="});
    constexpr auto switches = std::to_array<std::string_view>(
        {"-fshort-enums", "-fno-signed-char", "-fno-signed-wchar", "-mms-bitfields", "-malign-double",
         "-fpcc-struct-return", "-freg-struct-return", "-fexperimental-relative-c++-abi-vtables", "-fms-compatibility",
         "-fno-use-cxa-atexit"});
    std::string abi = "cc1-abi";
    const auto append = [&](const std::string& value) {
        abi += "/" + std::to_string(value.size()) + ":" + value;
    };
    for (std::size_t i = 0; i < job.size(); ++i) {
        const auto& option = job[i];
        if (machine_only && option != "-target-abi" && option != "-mfloat-abi")
            continue;
        if (std::ranges::contains(separate, option)) {
            if (i + 1 == job.size() || job[i + 1].empty())
                return std::nullopt;
            append(option);
            append(job[i + 1]);
        } else if (std::ranges::contains(switches, option) ||
                   std::ranges::any_of(joined, [&](auto prefix) { return option.starts_with(prefix); })) {
            append(option);
        }
    }
    return abi;
}

} // namespace

std::expected<InterfaceTarget, std::string> interface_target(const std::string& clang,
                                                             const std::vector<std::string>& arguments,
                                                             Language language, const std::string& selected) {
    const auto stages = one_compile(asked_jobs(clang, arguments, language, "-c"));
    std::string triple = selected;
    if (selected.contains("-apple-")) {
        auto deployment = apple_deployment(stages);
        if (!deployment)
            return std::unexpected(deployment.error());
        triple = std::move(*deployment);
    }
    const auto abi = stages.empty() ? std::nullopt : job_abi(stages.front());
    const auto agrees = [&](const std::vector<std::string>& job) {
        const auto actual = job_abi(job);
        if (actual == abi)
            return true;
        // With embedded bitcode the final backend reads IR. CPU features,
        // layouts and calling conventions are already in the IR. The driver
        // can repeat only the machine ABI options on that last job.
        return actual && &job == &stages.back() && job.size() >= 3 && job[job.size() - 3] == "-x" &&
               job[job.size() - 2] == "ir" && actual == job_abi(stages.front(), true);
    };
    if (!abi || !std::ranges::all_of(stages, agrees))
        return std::unexpected("could not identify a single target ABI in the Clang compile job");
    return InterfaceTarget{std::move(triple), *abi};
}

std::expected<std::optional<std::string>, std::string> assumed_end_of_loops(const std::string& clang,
                                                                            const std::vector<std::string>& arguments,
                                                                            Language language) {
    const auto asked = asked_jobs(clang, arguments, language, "-c");
    if (asked.empty())
        return std::unexpected("the Clang driver '" + clang +
                               "' could not be asked whether it takes the loops of the program to end");
    for (const auto& job : asked) {
        for (std::size_t index = 0; index < job.size(); ++index) {
            const std::string& option = job[index];
            // The compiler proper obeys it wherever it stands beside
            // `-fno-finite-loops`.
            if (option == "-ffinite-loops")
                return option;
            if (option != "-mllvm" || index + 1 == job.size())
                continue;
            // These give functions the attributes they name, `willreturn` and
            // `mustprogress` among them, and LLVM reads one dash or two.
            std::string_view name = job[++index];
            name.remove_prefix(std::min(name.find_first_not_of('-'), name.size()));
            if (name.starts_with("force-attribute") || name.starts_with("forceattrs-csv-path"))
                return "-mllvm " + job[index];
        }
    }
    return std::nullopt;
}

namespace {

// The option by which the compile job `job` has Clang insert calls. A type of
// coverage alone calls a function at each edge, unless the job counts there.
std::optional<std::string> inserting_option(const std::vector<std::string>& job) {
    const auto calls = std::ranges::find_if(job, [](std::string_view option) {
        return option.starts_with("-finstrument-function") || option == "-pg" || option == "-fxray-instrument" ||
               option.starts_with("-fsanitize-coverage-trace-") || option == "-fsanitize-coverage-indirect-calls" ||
               option.starts_with("-fsanitize-coverage-stack-depth-callback-min=");
    });
    if (calls != job.end())
        return *calls;
    const bool counts = std::ranges::any_of(job, [](std::string_view option) {
        return option == "-fsanitize-coverage-inline-8bit-counters" ||
               option == "-fsanitize-coverage-inline-bool-flag" || option == "-fsanitize-coverage-stack-depth";
    });
    const auto edges = std::ranges::find_if(
        job, [](std::string_view option) { return option.starts_with("-fsanitize-coverage-type="); });
    return edges == job.end() || counts ? std::nullopt : std::optional(*edges);
}

} // namespace

std::expected<std::optional<std::string>, std::string> inserted_calls(const std::string& clang,
                                                                      const std::vector<std::string>& arguments,
                                                                      Language language) {
    const auto asked = asked_jobs(clang, arguments, language, "-c");
    if (asked.empty())
        return std::unexpected("the Clang driver '" + clang +
                               "' could not be asked whether it puts calls into the functions of the program");
    for (const auto& job : asked) {
        if (std::optional<std::string> option = inserting_option(job))
            return option;
    }
    return std::nullopt;
}

std::expected<CompileTarget, std::string> compile_target(const std::string& clang,
                                                         const std::vector<std::string>& arguments, Language language) {
    const ScratchDirectory scratch;
    if (scratch.path().empty()) {
        return std::unexpected("could not create a directory to ask the Clang driver for its target");
    }
    const auto query = [&](std::string_view option) {
        std::vector<std::string> asked = arguments;
        asked.emplace_back(option);
        return ask_driver(clang, asked, scratch.path() / "answer");
    };

    CompileTarget target;
    const std::optional<std::string> triple = triple_answer(query("-print-target-triple"));
    const std::optional<std::string> effective = triple_answer(query("-print-effective-triple"));
    const std::optional<std::string> version = query("--version");
    if (!triple.has_value() || !effective.has_value() || !version.has_value()) {
        return std::unexpected("the Clang driver '" + clang +
                               "' could not be asked which target it compiles the program for");
    }
    // ARCH-CLANG-004, SPEC: ARITH-014. A matching triple alone says
    // nothing about whether both Clangs resolve the same C++ program.
    // Compare the release before analysis and before any proof search.
    const std::string driver = first_line(*version);
    const std::string analysis = clangbridge::clang_version();
    if (driver.empty())
        return std::unexpected("the Clang driver '" + clang + "' did not report its release");
    if (driver != analysis)
        return std::unexpected("the Clang driver release '" + driver.substr(0, 256) +
                               "' differs from the analysis release '" + analysis +
                               "'. Select a driver matching the loaded libclang");
    const std::expected<std::string, std::string> macros = predefined_macros(clang, arguments, language);
    if (!macros.has_value()) {
        return std::unexpected(macros.error());
    }
    const std::optional<LanguageMode> mode = language_of(*macros);
    if (!mode.has_value()) {
        const std::optional<std::string> value = defined_value(*macros, "__cplusplus");
        return std::unexpected("the Clang driver '" + clang +
                               "' compiles in a language mode this compiler does not know the meaning of "
                               "(__cplusplus " +
                               (value.has_value() ? *value : std::string("undefined")) + ")");
    }
    target.triple = *triple;
    target.effective = *effective;
    target.configuration_files = configuration_files(*version);

    // SPEC: ARITH-014
    // The driver's own program replaces an argument that begins with `@` with
    // those the file holds. One that stands behind an option, as in
    // `-mllvm=@file` or `-I@file`, it hands on, and the compiler proper
    // replaces it: the program is compiled with options that the analysis is
    // made without.
    const bool apple = *effective == *triple && triple->contains("-apple-");
    const bool named = std::ranges::any_of(arguments, [](std::string_view arg) { return arg.contains('@'); });
    const bool hands_on = named || !target.configuration_files.empty();
    if (apple || hands_on) {
        const auto jobs = asked_jobs(clang, arguments, language, "-c");
        if (hands_on) {
            if (jobs.empty())
                return std::unexpected("could not check whether Clang's compile job reads a response file");
            for (const auto& job : jobs) {
                const auto file = std::ranges::find_if(job, [](std::string_view arg) { return arg.starts_with('@'); });
                if (file != job.end())
                    return std::unexpected("Clang compiles it with the arguments that the response file '" + *file +
                                           "' holds, and the analysis does not read them (SPEC.md ARITH-014)");
            }
        }
        if (apple) {
            auto deployment = apple_deployment(one_compile(jobs));
            if (!deployment)
                return std::unexpected(deployment.error());
            target.effective = std::move(*deployment);
        }
    }

    // CXXTYPE-008 requires access to the bytes Clang tokenizes. A caller
    // can replace a file or load precompiled definitions before a macro
    // consumes a domain spelling. Its output may no longer contain '@'.
    // Check the caller's job before adding the compiler's own overlays.
    const auto preprocessing_job = [&](std::vector<std::string> asked) -> std::optional<std::vector<std::string>> {
        const auto probe = scratch.path() / "source.cpp";
        const auto listed = scratch.path() / "source.jobs";
        if (!write_scratch_file(probe, ""))
            return std::nullopt;
        asked.insert(asked.end(), {"-Qunused-arguments", "-E", "-###", "-x", source_type(language), probe.string()});
        const auto result = run_capturing_stderr(clang, asked, listed);
        const auto listing =
            result.started && !result.signaled && result.exit_code == 0 ? read_answer(listed) : std::nullopt;
        auto jobs = listing ? compile_jobs(*listing) : std::vector<std::vector<std::string>>{};
        return jobs.empty() ? std::nullopt : std::optional(std::move(jobs.front()));
    };
    if (!target.configuration_files.empty() || std::ranges::any_of(arguments, [](std::string_view arg) {
            return arg.contains("vfsoverlay") || arg.contains("remap-file") || arg.contains("include-pch") ||
                   arg.contains("fmodule-file");
        })) {
        const auto job = preprocessing_job(asking_only(arguments));
        if (!job)
            return std::unexpected("could not check Clang's preprocessing inputs");
        for (const auto& option : *job) {
            if (option == "--vfsoverlay" || option == "-ivfsoverlay" || option == "-vfsoverlay" ||
                option == "-remap-file" || option == "-include-pch" || option.starts_with("-fmodule-file="))
                return std::unexpected("cannot check mathematical domain tokens with Clang option '" + option +
                                       "' (SPEC.md CXXTYPE-008)");
        }
    }

    // A configuration file can inject -D options outside the command
    // line that preprocess_domains protected. Check the effective options
    // of those files alone, so a direct -D from the caller remains valid.
    if (!target.configuration_files.empty()) {
        std::vector<std::string> asked{"--no-default-config"};
        for (const auto& file : target.configuration_files)
            asked.push_back("--config=" + file);
        const auto job = preprocessing_job(std::move(asked));
        if (!job)
            return std::unexpected("could not check macro definitions from the Clang configuration");
        for (std::size_t i = 0; i < job->size(); ++i) {
            const auto& option = (*job)[i];
            if (!option.starts_with("-D"))
                continue;
            const auto& definition = option == "-D" && i + 1 < job->size() ? (*job)[i + 1] : option;
            if (definition.contains("??") && !frontend::domain_offsets(definition, true).empty())
                return std::unexpected("a Clang configuration defines a macro containing a mathematical domain "
                                       "under trigraph translation (SPEC.md CXXTYPE-008)");
            if (!frontend::domain_offsets(definition).empty())
                return std::unexpected("a Clang configuration defines a macro containing a mathematical domain "
                                       "outside the protected command line (SPEC.md CXXTYPE-008)");
        }
    }
    target.language = *mode;
    target.wide_character = wide_character_of(*macros);
    target.int_width = int_width_of(*macros);
    // SPEC: ARITH-014. Clang resolves types for the effective target.
    // Also require its preprocessing environment to describe that same
    // WebAssembly data model before checking a target-dependent claim.
    if (effective->starts_with("wasm32-") || effective->starts_with("wasm64-")) {
        const bool memory64 = effective->starts_with("wasm64-");
        const std::string_view width = memory64 ? "64" : "32";
        const std::string_view bytes = memory64 ? "8" : "4";
        if (defined_value(*macros, "__CHAR_BIT__") != "8" || target.int_width != 32 ||
            defined_value(*macros, "__SIZEOF_INT__") != "4" || defined_value(*macros, "__LONG_WIDTH__") != width ||
            defined_value(*macros, "__SIZE_WIDTH__") != width || defined_value(*macros, "__POINTER_WIDTH__") != width ||
            defined_value(*macros, "__PTRDIFF_WIDTH__") != width ||
            defined_value(*macros, "__INTPTR_WIDTH__") != width ||
            defined_value(*macros, "__UINTPTR_WIDTH__") != width ||
            defined_value(*macros, "__SIZEOF_POINTER__") != bytes ||
            defined_value(*macros, "__SIZEOF_LONG__") != bytes ||
            defined_value(*macros, "__SIZEOF_SIZE_T__") != bytes ||
            defined_value(*macros, "__SIZEOF_PTRDIFF_T__") != bytes)
            return std::unexpected("inconsistent WebAssembly data model for '" + *effective +
                                   "': expected 8-bit bytes, 32-bit int and " + std::string(width) +
                                   "-bit long, size_t, ptrdiff_t and pointers (SPEC.md ARITH-014)");
    }
    target.floating = floating_target(clang, arguments, *macros, target.configuration_files, language);
    return target;
}

std::optional<std::string> argument_editing_environment() {
    constexpr const char* kVariable = "CCC_OVERRIDE_OPTIONS";
    // Set at all, even empty: it is the driver's to read, not this program's.
    // NOLINTNEXTLINE(concurrency-mt-unsafe): nothing in this program writes the environment.
    if (std::getenv(kVariable) != nullptr) {
        return std::string(kVariable);
    }
    return std::nullopt;
}

std::vector<std::string> analysis_arguments(const std::vector<std::string>& unit, const CompileTarget& target) {
    // What the program is compiled with. An option its compile lost is lost
    // here too, and where it decides the target, what the analysis resolves is
    // no longer what the driver compiles the source for, and is refused.
    const std::vector<std::string> arguments = runtime_arguments(unit, target.effective);
    // A configuration file the arguments name is read as the driver found it,
    // below, and not looked for again: libclang, which runs as a `clang` of its
    // own, does not search the driver's directory for a name without one, and
    // would read another file of that name, or none. Each option is left out
    // with its value, so no other option takes it (SPEC.md ARITH-014).
    std::vector<std::string> given;
    for (std::size_t index = 0; index < arguments.size();) {
        const std::size_t end = std::min(arguments.size(), index + 1 + separate_values(arguments[index]));
        const bool names_configuration = arguments[index] == "--config" || arguments[index].starts_with("--config=");
        if (!names_configuration) {
            for (std::size_t kept = index; kept < end; ++kept) {
                given.push_back(arguments[kept]);
            }
        }
        index = end;
    }
    // The configuration files the driver read, and none the analysis would
    // find by defaults of its own: a configuration file may add any option.
    given.emplace_back("--no-default-config");
    for (const std::string& file : target.configuration_files) {
        given.push_back("--config=" + file);
    }
    // The target the driver selects, whatever named it: an option, the prefix
    // of the driver's own name, or a configuration file.
    given.push_back("--target=" + target.triple);
    // The language mode the driver compiles in, whatever selected it: an
    // option, a configuration file, or the driver's own default.
    given.push_back("-std=" + target.language.name());
    return given;
}

std::optional<std::string> expansion_of(const std::string& clang, const std::vector<std::string>& arguments,
                                        Language language, std::string_view text) {
    const ScratchDirectory scratch;
    const std::filesystem::path probe = scratch.path() / "expansion.cpp";
    if (scratch.path().empty() || !write_scratch_file(probe, text)) {
        return std::nullopt;
    }
    std::vector<std::string> asked;
    for (std::size_t index = 0; index < arguments.size();) {
        const std::size_t end = std::min(arguments.size(), index + 1 + separate_values(arguments[index]));
        if (!arguments[index].starts_with("-M")) {
            asked.insert(asked.end(), arguments.begin() + static_cast<std::ptrdiff_t>(index),
                         arguments.begin() + static_cast<std::ptrdiff_t>(end));
        }
        index = end;
    }
    asked.insert(asked.end(), {"-Wno-everything", "-x", source_type(language), "-E", "-P", probe.string()});
    const std::optional<std::string> answer = ask_driver(clang, asked, scratch.path() / "expansion.out");
    if (!answer.has_value()) {
        return std::nullopt;
    }
    std::string_view value = *answer;
    while (!value.empty() && (value.back() == '\n' || value.back() == '\r' || value.back() == ' ')) {
        value.remove_suffix(1);
    }
    while (!value.empty() && (value.front() == '\n' || value.front() == ' ')) {
        value.remove_prefix(1);
    }
    return std::string(value);
}

} // namespace cppl::driver::detail
