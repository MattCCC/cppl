#include "domain_preprocessing.hpp"

#include "arguments.hpp"
#include "cppl/driver/dependencies.hpp"
#include "cppl/driver/options.hpp"
#include "cppl/driver/process.hpp"
#include "cppl/driver/scratch.hpp"
#include "cppl/frontend/token.hpp"
#include "cppl/source/digest.hpp"

#include <algorithm>
#include <cstddef>
#include <expected>
#include <filesystem>
#include <fstream>
#include <ios>
#include <iostream>
#include <map>
#include <optional>
#include <set>
#include <string>
#include <string_view>
#include <system_error>
#include <utility>
#include <vector>

namespace cppl::driver::detail {
namespace {

// The whole of a file. A pipe has no size to ask for, and a stream buffer
// inserted into a stream goes over one character at a time, so it is read by
// blocks: every header of a unit is read here, and its preprocessed text.
std::optional<std::string> bytes(const std::filesystem::path& path) {
    std::ifstream file(path, std::ios::binary);
    if (!file)
        return std::nullopt;
    std::string content;
    std::string block(65536, '\0');
    while (file.read(block.data(), static_cast<std::streamsize>(block.size())) || file.gcount() > 0)
        content.append(block, 0, static_cast<std::size_t>(file.gcount()));
    if (file.bad())
        return std::nullopt;
    return content;
}

ProcessResult failure(std::string reason) {
    return ProcessResult{.error = "protecting mathematical domain tokens (SPEC.md CXXTYPE-008): " + std::move(reason)};
}

// Where `text`, what Clang preprocessed `input` to, holds a domain token, if it
// does. A protected token keeps the marker before its name through every
// expansion, and names no domain with it, so this one was read from a source no
// pass protected, such as a precompiled header or an option handed to the
// preprocessor itself, or a macro put it together from an `@` and a name it was
// given. Either way a macro may have chosen which domain it names.
std::optional<std::string> unprotected_domain(std::string_view text, const std::string& input) {
    const std::vector<std::size_t> offsets = frontend::domain_offsets(text);
    if (offsets.empty())
        return std::nullopt;
    std::string where = "'" + input + "'";
    const auto unit = frontend::lex(text, input);
    const auto& tokens = unit.tokens();
    const auto token = std::ranges::find_if(
        tokens, [&](const frontend::Token& candidate) { return candidate.span.offset == offsets.front(); });
    if (token != tokens.end()) {
        const auto location = unit.location_of(*token);
        where = location.file + ":" + std::to_string(location.line) + ":" + std::to_string(location.column);
    }
    return "the domain at " + where +
           " does not come from an '@' and a name written together in a source this compilation reads, so a macro may "
           "have chosen the name; write the domain whole, in a source file or a -D definition";
}

std::optional<Options> split(const std::vector<std::string>& command) {
    std::vector<const char*> argv{"cppl"};
    for (const auto& word : command)
        argv.push_back(word.c_str());
    auto options = parse(static_cast<int>(argv.size()), argv.data());
    if (options.arguments != command || options.option_value.size() != command.size())
        return std::nullopt;
    return options;
}

// Queries must never overwrite the requested dependency and output files, and
// name the target of the rule they read.
std::optional<std::vector<std::string>> probe_arguments(const std::vector<std::string>& given,
                                                        const std::filesystem::path* replacement = nullptr) {
    const std::vector<std::string> command = without_handed_rule(given);
    const auto options = split(command);
    if (!options || (replacement && options->positional.size() != 1))
        return std::nullopt;
    std::vector<std::string> probe;
    for (std::size_t i = 0; i < command.size();) {
        const auto& arg = command[i];
        const auto end = i + option_span(*options, i);
        if (replacement && i == options->positional.front()) {
            probe.push_back(replacement->string());
            i = end;
            continue;
        }
        if (arg != "-o" && arg != "-P" && arg != "-M" && arg != "-MM" && arg != "-MD" && arg != "-MMD" &&
            arg != "-MP" && arg != "-MG" && arg != "-MV" && !arg.starts_with("-MF") && !arg.starts_with("-MQ") &&
            !arg.starts_with("-MT") && !arg.starts_with("-MJ")) {
            for (auto j = i; j < end; ++j)
                probe.push_back(command[j]);
        }
        i = end;
    }
    return probe;
}

// A pp-number cannot name a macro, including a parameter of the macro
// currently being defined. Keep the @ as a token boundary. In particular,
// the identifier before it can still expand. The marker is derived from the
// input, never a path that varies between scratch directories.
struct Domains {
    std::filesystem::path scratch;
    std::string marker;
    std::map<std::string, std::string> files;

    const std::string& driver;
    const std::vector<std::string>& arguments;
    const std::string& primary;
    bool command_defines = false;
    std::optional<bool> trigraphs = std::nullopt;

    // An implicit language default, a configuration file or an explicit
    // option can enable trigraphs. Ask the actual preprocessor once, only
    // when an input holds a trigraph and, read one way or the other, a
    // domain. A translated hash starts a directive, an untranslated sequence
    // does not.
    bool prepare(std::string_view text) {
        if (trigraphs.has_value() || !text.contains("??") ||
            (frontend::domain_offsets(text, false).empty() && frontend::domain_offsets(text, true).empty()))
            return true;
        const auto source = scratch / ("probe" + std::filesystem::path(primary).extension().string());
        const auto output = scratch / "mode.i";
        auto probe = probe_arguments(arguments, &source);
        const auto name = "_" + marker;
        const auto code = "#undef " + name +
                          "\n?"
                          "?=define " +
                          name + "\n#ifdef " + name + "\n" + marker + "on\n#else\n" + marker + "off\n#endif\n";
        if (!probe || !write_scratch_file(source, code))
            return false;
        probe->insert(probe->end(), {"-o", output.string()});
        const auto result = run_capturing_stderr(driver, *probe, scratch / "mode.err");
        if (!result.started || result.signaled || result.exit_code != 0)
            return false;
        const auto answer = bytes(output);
        if (!answer || answer->contains(marker + "on") == answer->contains(marker + "off"))
            return false;
        trigraphs = answer->contains(marker + "on");
        return true;
    }

    std::optional<std::string> encode(std::string_view text) const {
        const auto offsets = frontend::domain_offsets(text, trigraphs.value_or(false));
        if (offsets.empty())
            return std::nullopt;
        std::string copy;
        std::size_t next = 0;
        for (const auto offset : offsets) {
            copy.append(text.substr(next, offset + 1 - next));
            copy += marker;
            next = offset + 1;
        }
        copy.append(text.substr(next));
        return copy;
    }

    bool protect(const std::string& path, std::string_view text, bool stream = false) {
        if (text.contains(marker) || !prepare(text))
            return false;
        const auto copy = encode(text);
        if (!copy && !stream)
            return true;
        const auto destination = scratch / ("domain-" + std::to_string(files.size()));
        if (!write_scratch_file(destination, copy ? std::string_view(*copy) : text))
            return false;
        files.emplace(path, destination.string());
        return true;
    }

    // Only -D operands are replacement lists. Compiler option values and
    // file names containing '@' retain their exact command-line spelling.
    bool protect_defines(std::vector<std::string>& command) {
        if (std::ranges::none_of(command, [](const auto& word) { return word.contains('@'); }))
            return true;
        const auto options = split(command);
        if (!options || std::ranges::any_of(command, [&](const auto& word) { return word.contains(marker); }))
            return false;
        for (std::size_t i = 0; i < command.size(); ++i) {
            if (options->option_value[i])
                continue;
            const std::string_view flag = command[i];
            if (!prepare(flag))
                return false;
            if (flag == "-D" || flag == "--define-macro") {
                ++i;
                if (i == command.size())
                    return false;
            } else if (flag == "-Xpreprocessor" || flag == "-Xclang") {
                if (i + 1 == command.size())
                    return false;
                ++i;
                if (command[i] == "-D" && i + 2 < command.size() && command[i + 1] == flag) {
                    i += 2;
                } else if (!command[i].starts_with("-D")) {
                    continue;
                }
            } else if (!flag.starts_with("-D") && !flag.starts_with("--define-macro=") && !flag.starts_with("-Wp,-D") &&
                       !flag.starts_with("-Xclang=-D")) {
                if (flag.starts_with("-Wp,") && !frontend::domain_offsets(flag, trigraphs.value_or(false)).empty())
                    return false;
                continue;
            }
            // A comma separates preprocessor options in -Wp. A domain
            // in a later option could belong to a filename or to another
            // definition. Require a separate -D in that case.
            if (flag.starts_with("-Wp,-D")) {
                const auto next = flag.find(',', flag.starts_with("-Wp,-D,") ? 7 : 6);
                if (next != std::string_view::npos &&
                    !frontend::domain_offsets(flag.substr(next), trigraphs.value_or(false)).empty())
                    return false;
            }
            if (!prepare(command[i]))
                return false;
            if (auto encoded = encode(command[i])) {
                command[i] = std::move(*encoded);
                command_defines = true;
            }
        }
        return true;
    }

    ProcessResult expand(const std::string& clang, std::vector<std::string> command,
                         const std::filesystem::path& diagnostics = {}) const {
        const auto invoke = [&] {
            return diagnostics.empty() ? run(clang, command) : run_capturing_stderr(clang, command, diagnostics);
        };
        if (files.empty())
            return invoke();
        const auto overlay = file_overlay(files);
        const auto path = scratch / "domains.json";
        if (!overlay || !write_scratch_file(path, *overlay))
            return failure("could not write Clang's source overlay");
        command.insert(command.begin(), {"-vfsoverlay", path.string()});
        return invoke();
    }

    // Expand directives (including conditional includes) without expanding
    // ordinary tokens. Even a function-like macro of the wrong arity for
    // @Z(x) cannot prevent discovery of the header that wrote it. Intersect
    // real dependencies with entered files. A line marker alone grants no
    // access to a path, and a binary resource of #embed is not source.
    std::optional<std::string> protect_headers(const std::string& clang, const std::vector<std::string>& command,
                                               const std::string& input) {
        auto flags = probe_arguments(command);
        if (!flags)
            return "could not identify the preprocessor options";
        auto probe = std::move(*flags);
        const auto rule = scratch / "headers.d";
        const auto listing = scratch / "headers.i";
        probe.insert(probe.end(),
                     {"-fdirectives-only", "-MD", "-MF", rule.string(), "-MT", "cppl-domains", "-o", listing.string()});
        const auto listed = expand(clang, std::move(probe), scratch / "headers.err");
        if (!listed.started || listed.signaled || listed.exit_code != 0)
            return "Clang could not list the included files of '" + input + "'";
        const auto dependencies = bytes(rule);
        const auto source = bytes(listing);
        if (!dependencies || !source)
            return "could not read Clang's include list";
        const std::expected<std::vector<std::string>, std::string> names =
            make_prerequisites(*dependencies, "cppl-domains");
        if (!names)
            return "could not parse Clang's include list: " + names.error();
        const auto unit = frontend::lex(*source, input);
        // A dependency rule can omit a leading ./ printed by a line
        // marker. Compare names consistently, open only rule entries.
        const auto key = [](const std::filesystem::path& path) {
            std::error_code error;
            const auto absolute = std::filesystem::absolute(path, error);
            return error ? path : absolute.lexically_normal();
        };
        std::set<std::filesystem::path> entered;
        for (const auto& file : unit.files()) {
            if (!file.empty() && file.front() != '<' && unit.included_at(file))
                entered.insert(key(file));
        }
        entered.erase(key(input));
        for (const auto& file : *names) {
            if (files.contains(file) || !entered.contains(key(file)))
                continue;
            std::error_code error;
            if (!std::filesystem::is_regular_file(file, error))
                return "could not read included file '" + file + "' as source";
            const auto header = bytes(file);
            if (!header || !protect(file, *header))
                return "could not protect included file '" + file + "'";
        }
        return std::nullopt;
    }
};

} // namespace

ProcessResult preprocess_domains(const std::string& clang, const std::vector<std::string>& given,
                                 const std::string& input, const std::filesystem::path& output, bool& restored) {
    restored = false;
    const std::vector<std::string> arguments = without_printing(given);
    std::error_code error;
    // A named pipe is consumed once. Clang must read the same bytes from
    // the overlay for discovery, expansion and (via the .ii) compilation.
    const auto status = std::filesystem::status(input, error);
    const bool stream = std::filesystem::is_fifo(status) || std::filesystem::is_character_file(status);
    const auto written = stream || std::filesystem::is_regular_file(status) ? bytes(input) : std::nullopt;
    if (!written) {
        if (stream)
            return failure("could not capture the input stream '" + input + "'");
        // Preserve the driver's diagnostic for a missing or unreadable file.
        auto process = run(clang, arguments);
        if (process.started && !process.signaled && process.exit_code == 0)
            return failure("could not inspect the original source of '" + input + "'");
        return process;
    }
    const ScratchDirectory scratch;
    if (scratch.path().empty())
        return failure("could not create the source overlay directory");
    Domains domains{scratch.path(), "0cppl_" + source::hash_bytes(*written).to_hex() + "_", {}, clang, arguments,
                    input};
    if (!domains.protect(input, *written, stream))
        return failure("could not protect '" + input + "'");
    auto command = arguments;
    if (!domains.protect_defines(command))
        return failure("could not identify command-line macro definitions");
    // Delay diagnostics until we know which preprocessing describes the
    // unit. In particular do not print errors about macros in a header
    // whose domain spellings have yet to be protected.
    const auto diagnostics = scratch.path() / "preprocess.err";
    auto process = domains.expand(clang, command, diagnostics);
    const auto replay = [&] {
        std::ifstream log(diagnostics, std::ios::binary);
        if (log && log.peek() != std::char_traits<char>::eof())
            std::cerr << log.rdbuf();
        return process;
    };
    if (!process.started || process.signaled)
        return replay();
    const auto prefix = "@" + domains.marker;
    // A macro can use a domain argument to select another argument and
    // discard the entire spelling. No '@' need survive in Clang's output.
    // Inspect inputs that can contain directives (including digraphs and
    // trigraphs), as well as forced includes and preprocessor options.
    const bool may_include =
        written->find_first_of("#%?") != std::string::npos || std::ranges::any_of(command, [](const auto& arg) {
            return arg.starts_with("-include") || arg.starts_with("-imacros") || arg == "--include" ||
                   arg.starts_with("--include=") || arg == "--imacros" || arg.starts_with("--imacros=") ||
                   arg.starts_with("-Wp,") || arg.starts_with("-Xclang=") || arg == "-Xclang" ||
                   arg == "-Xpreprocessor" || arg.starts_with("--config") || arg.starts_with('@');
        });
    const auto initial = domains.files.size();
    if (may_include) {
        // Protecting a conditional can change which header Clang enters.
        // Each additional pass must have protected a previously unseen file.
        for (;;) {
            const auto before = domains.files.size();
            if (const auto reason = domains.protect_headers(clang, command, input))
                return process.exit_code == 0 ? failure(*reason) : replay();
            if (domains.files.size() == before)
                break;
        }
    }
    if (domains.files.size() != initial) {
        process = domains.expand(clang, command);
    } else {
        replay();
    }
    if (!process.started || process.signaled || process.exit_code != 0)
        return process;
    const auto text = bytes(output);
    if (!text)
        return failure("could not read the preprocessed form of '" + input + "'");
    if (auto unprotected = unprotected_domain(*text, input))
        return failure(std::move(*unprotected));
    if (domains.files.empty() && !domains.command_defines)
        return process;
    // Stringization may have copied a protected spelling into a literal.
    // Restore those copies as well, before token recognition or hashing.
    std::string decoded;
    std::size_t next = 0;
    for (;;) {
        const auto at = text->find(prefix, next);
        if (at == std::string::npos)
            break;
        decoded.append(*text, next, at + 1 - next);
        next = at + prefix.size();
        restored = true;
    }
    decoded.append(*text, next);
    if (decoded.contains(domains.marker))
        return failure("the preprocessor changed a protected spelling");
    restored = restored || stream;
    if (restored && !write_scratch_file(output, decoded))
        return failure("could not restore the domain tokens of '" + input + "'");
    return process;
}

} // namespace cppl::driver::detail
