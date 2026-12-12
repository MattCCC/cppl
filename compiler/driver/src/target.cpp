#include "target.hpp"

#include "cppl/clang/bridge.hpp"
#include "cppl/driver/options.hpp"
#include "cppl/driver/process.hpp"
#include "cppl/driver/scratch.hpp"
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

std::optional<std::string> read_bounded(const std::filesystem::path& path) {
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

} // namespace

std::string LanguageMode::name() const {
    return (gnu ? "gnu++" : "c++") + std::string(standard_name(standard));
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

std::expected<std::string, std::string> predefined_macros(const std::string& clang,
                                                          const std::vector<std::string>& arguments,
                                                          Language language) {
    const ScratchDirectory scratch;
    const std::filesystem::path probe = scratch.path() / "mode.cpp";
    if (scratch.path().empty() || !write_scratch_file(probe, "")) {
        return std::unexpected("could not create a file to ask the Clang driver for its language mode");
    }
    std::vector<std::string> asked;
    for (std::size_t index = 0; index < arguments.size();) {
        const std::size_t end = std::min(arguments.size(), index + 1 + separate_values(arguments[index]));
        if (!writes_beside(arguments[index])) {
            asked.insert(asked.end(), arguments.begin() + static_cast<std::ptrdiff_t>(index),
                         arguments.begin() + static_cast<std::ptrdiff_t>(end));
        }
        index = end;
    }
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
    return std::move(*dump);
}

std::expected<LanguageMode, std::string> language_mode(const std::string& clang,
                                                       const std::vector<std::string>& arguments, Language language) {
    const std::expected<std::string, std::string> dump = predefined_macros(clang, arguments, language);
    if (!dump.has_value()) {
        return std::unexpected(dump.error());
    }
    const std::optional<LanguageMode> mode = language_of(*dump);
    if (!mode.has_value()) {
        const std::optional<std::string> value = defined_value(*dump, "__cplusplus");
        return std::unexpected("the Clang driver '" + clang +
                               "' compiles in a language mode this compiler does not "
                               "know the meaning of (__cplusplus " +
                               (value.has_value() ? *value : std::string("undefined")) + ")");
    }
    return *mode;
}

std::optional<std::string> ask_driver(const std::string& clang, const std::vector<std::string>& arguments,
                                      const std::filesystem::path& answer) {
    const ProcessResult result = run_capturing_stdout(clang, arguments, answer);
    if (!result.started || result.signaled || result.exit_code != 0) {
        return std::nullopt;
    }
    return read_bounded(answer);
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
    target.language = *mode;
    target.wide_character = wide_character_of(*macros);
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

std::vector<std::string> analysis_arguments(const std::vector<std::string>& arguments, const CompileTarget& target) {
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

} // namespace cppl::driver::detail
