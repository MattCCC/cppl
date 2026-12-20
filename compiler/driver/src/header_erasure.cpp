#include "header_erasure.hpp"

#include "arguments.hpp"
#include "cppl/diagnostics/diagnostic.hpp"
#include "cppl/driver/options.hpp"
#include "cppl/driver/process.hpp"
#include "cppl/driver/scratch.hpp"
#include "cppl/erasure/header.hpp"
#include "cppl/frontend/token.hpp"
#include "cppl/source/digest.hpp"
#include "cppl/source/location.hpp"
#include "domain_preprocessing.hpp"

#include <array>
#include <cstddef>
#include <filesystem>
#include <fstream>
#include <ios>
#include <iostream>
#include <optional>
#include <sstream>
#include <string>
#include <string_view>
#include <system_error>
#include <utility>
#include <vector>

namespace cppl::driver::detail {

namespace {

// A language mode the header is read in.
struct Mode {
    std::string_view name;                              // as a diagnostic names it
    std::string_view language;                          // as `-x` selects it for a header
    bool cxx = false;                                   // whether the command's C++ standard applies to it
    frontend::Dialect dialect = frontend::Dialect::Cpp; // as C++L reads it (RFC 0032 CLI-007)
};

// C++ first: it is C++L's own language, and the one mode a header must be read
// in (SPEC.md TU-008).
constexpr std::array<Mode, 4> kModes = {{
    {"C++", "c++-header", true, frontend::Dialect::Cpp},
    {"Objective-C++", "objective-c++-header", true, frontend::Dialect::ObjectiveCpp},
    {"C", "c-header", false, frontend::Dialect::Cpp},
    {"Objective-C", "objective-c-header", false, frontend::Dialect::ObjectiveCpp},
}};

void report(diagnostics::Engine& engine, diagnostics::Severity severity, diagnostics::Category category,
            source::SourceLocation location, std::string message, std::string note) {
    diagnostics::Diagnostic diagnostic;
    diagnostic.severity = severity;
    diagnostic.category = category;
    diagnostic.location = std::move(location);
    diagnostic.message = std::move(message);
    if (!note.empty()) {
        diagnostic.notes.push_back(diagnostics::Note{std::move(note), diagnostic.location});
    }
    engine.report(std::move(diagnostic));
}

std::optional<std::string> read_file(const std::filesystem::path& path) {
    std::ifstream stream(path, std::ios::binary);
    if (!stream) {
        return std::nullopt;
    }
    std::ostringstream buffer;
    buffer << stream.rdbuf();
    return buffer.str();
}

// Why the command cannot erase a header, when it cannot.
std::optional<std::string> refused_command(const Options& options) {
    constexpr std::string_view kOption = "'--cppl-emit-erased-header'";
    if (options.command != Command::Build) {
        return "'cppl " + std::string(describe(options.command)) + "' writes nothing, and " + std::string(kOption) +
               " names a file to write";
    }
    if (options.passthrough || options.inputs.size() != 1 || options.positional.size() != 1 ||
        !options.inputs.front().is_header) {
        return std::string(kOption) + " erases the one header a command names, and this command names " +
               (options.passthrough ? std::string("no compilation")
                                    : std::to_string(options.positional.size()) + " input" +
                                          (options.positional.size() == 1 ? " that is not a header" : "s"));
    }
    if (options.explicit_language) {
        return "'-x' is not supported with " + std::string(kOption) +
               ": the header is read in each of C++, Objective-C++, C and Objective-C";
    }
    if (!options.output.empty()) {
        return "'-o' is not supported with " + std::string(kOption) + ", which names the file it writes";
    }
    for (const auto& [option, given] :
         {std::pair<std::string_view, bool>{"--cppl-emit-interface", !options.emit_interface.empty()},
          std::pair<std::string_view, bool>{"--cppl-emit-trust-report", !options.emit_trust_report.empty()},
          std::pair<std::string_view, bool>{"--cppl-emit-projection", !options.emit_projection.empty()},
          std::pair<std::string_view, bool>{"--cppl-emit-evidence", !options.emit_evidence.empty()},
          std::pair<std::string_view, bool>{"--cppl-import-interface", !options.import_interfaces.empty()},
          std::pair<std::string_view, bool>{"--cppl-proof-cache", !options.proof_cache.empty()},
          std::pair<std::string_view, bool>{"--cppl-proof-cache-memory", options.proof_cache_memory != 0},
          std::pair<std::string_view, bool>{"--cppl-trust-report", options.trust_report}}) {
        if (given) {
            return std::string(kOption) + " erases a header and verifies nothing, so '" + std::string(option) +
                   "' has nothing to do";
        }
    }
    return std::nullopt;
}

bool dependency_option(std::string_view argument) {
    return argument == "-MD" || argument == "-MMD" || argument == "-MP" || argument == "-MG" || argument == "-MV" ||
           argument.starts_with("-MF") || argument.starts_with("-MT") || argument.starts_with("-MQ");
}

// SPEC: TU-008. The standard for each pair of languages is independent.
// Leave unknown values for Clang to diagnose in the required C++ reading.
bool other_standard(const Options& options, std::size_t index, const Mode& mode) {
    const std::string_view argument = options.arguments[index];
    if (argument == "--std" && index + 1 < options.arguments.size())
        return is_c_standard(options.arguments[index + 1]) == mode.cxx;
    if (argument.starts_with("-std=") || argument.starts_with("--std="))
        return is_c_standard(argument.substr(argument.find('=') + 1)) == mode.cxx;
    return false;
}

// The command's options as a reading in `mode` preprocesses the header with:
// the build's own, without its inputs, its outputs and its dependency file, and
// without standards for the other language. Each option goes with all
// of its values or none of them (SPEC.md ARITH-014).
std::vector<std::string> reading_arguments(const Options& options, const Mode& mode) {
    std::vector<bool> input(options.arguments.size(), false);
    for (const std::size_t index : options.positional) {
        if (index < input.size()) {
            input[index] = true;
        }
    }
    std::vector<std::string> kept;
    for (std::size_t index = 0; index < options.arguments.size();) {
        const std::string& argument = options.arguments[index];
        const std::size_t span = option_span(options, index);
        const bool removed = input[index] || argument == "-o" || argument == "-c" || argument == "-S" ||
                             argument == "-fsyntax-only" || dependency_option(argument) ||
                             other_standard(options, index, mode);
        if (!removed) {
            for (std::size_t value = index; value < index + span; ++value) {
                kept.push_back(options.arguments[value]);
            }
        }
        index += span;
    }
    return kept;
}

// Has Clang read the header in `mode`, reading `replacement` in its place when
// one is given, so that the erased header is read under the header's own name,
// from its own directory: preprocessed into `output`, or, when there is none,
// only checked.
ProcessResult clang_reads(const Options& options, const Mode& mode, const std::string& header,
                          const std::filesystem::path* output, const std::filesystem::path* replacement) {
    std::vector<std::string> arguments = reading_arguments(options, mode);
    arguments.emplace_back(output != nullptr ? "-E" : "-fsyntax-only");
    arguments.emplace_back("-w");
    if (replacement != nullptr) {
        arguments.emplace_back("-Xclang");
        arguments.emplace_back("-remap-file");
        arguments.emplace_back("-Xclang");
        arguments.push_back(header + ";" + replacement->string());
    }
    arguments.emplace_back("-x");
    arguments.emplace_back(mode.language);
    arguments.push_back(header);
    if (output != nullptr) {
        arguments.emplace_back("-o");
        arguments.push_back(output->string());
        if (mode.cxx && replacement == nullptr) {
            bool restored = false;
            return preprocess_domains(options.clang, arguments, header, *output, restored);
        }
    }
    return run(options.clang, arguments);
}

// Writes `text` to `destination` whole or not at all.
bool write_whole(const std::string& destination, std::string_view text) {
    std::filesystem::path partial(destination);
    partial += ".partial-" + source::hash_bytes(text).to_short_hex(16);
    if (!write_scratch_file(partial, text)) {
        return false;
    }
    std::error_code error;
    std::filesystem::rename(partial, destination, error);
    if (error) {
        std::filesystem::remove(partial, error);
        return false;
    }
    return true;
}

} // namespace

int emit_erased_header(const Options& options, diagnostics::Engine& engine) {
    if (const std::optional<std::string> refused = refused_command(options)) {
        std::cerr << "cppl: error: " << *refused << "\n";
        return 1;
    }
    const std::string& header = options.inputs.front().path;
    const source::SourceLocation whole{header, 1, 1};
    // Clang's option names the header and its replacement apart by a `;`.
    if (header.find(';') != std::string::npos) {
        std::cerr << "cppl: error: '" << header << "' cannot be erased: its path holds a ';'\n";
        return 1;
    }
    std::error_code same_error;
    if (std::filesystem::equivalent(header, options.emit_erased_header, same_error) && !same_error) {
        std::cerr << "cppl: error: '" << options.emit_erased_header
                  << "' is the header itself: its erased form is written beside it, never over it\n";
        return 1;
    }
    const std::optional<std::string> written = read_file(header);
    if (!written.has_value()) {
        std::cerr << "cppl: error: could not read '" << header << "'\n";
        return 1;
    }
    const ScratchDirectory scratch;
    if (scratch.path().empty() || scratch.path().string().find(';') != std::string::npos) {
        std::cerr << "cppl: error: could not create an isolated directory to erase '" << header << "' in\n";
        return 1;
    }

    // The header as each mode reads it. The texts are all read before any
    // reading names one, so none moves.
    std::vector<const Mode*> modes;
    std::vector<std::string> texts;
    texts.reserve(kModes.size());
    for (std::size_t index = 0; index < kModes.size(); ++index) {
        const Mode& mode = kModes[index];
        const std::filesystem::path output = scratch.path() / ("read-" + std::to_string(index) + ".i");
        const ProcessResult result = clang_reads(options, mode, header, &output, nullptr);
        if (!result.started || result.signaled) {
            std::cerr << "cppl: error: " << result.error << "\n";
            return 1;
        }
        if (result.exit_code != 0) {
            if (index == 0) {
                report(engine, diagnostics::Severity::Error, diagnostics::Category::UnsupportedSemantics, whole,
                       "'" + header + "' cannot be erased: Clang cannot preprocess it as C++",
                       "a shared header carrying C++L is read as C++ first (SPEC.md TU-008)");
                return 1;
            }
            report(engine, diagnostics::Severity::Warning, diagnostics::Category::UnsupportedSemantics, whole,
                   "'" + header + "' is not read as " + std::string(mode.name) +
                       ": Clang cannot preprocess it in that mode here",
                   "a word that may begin a C++L construct on a line only " + std::string(mode.name) +
                       " would read is refused (SPEC.md TU-008)");
            continue;
        }
        std::optional<std::string> text = read_file(output);
        if (!text.has_value()) {
            std::cerr << "cppl: error: could not read the preprocessed form of '" << header << "'\n";
            return 1;
        }
        modes.push_back(&mode);
        texts.push_back(std::move(*text));
    }
    std::vector<erasure::HeaderReading> readings;
    readings.reserve(texts.size());
    for (std::size_t index = 0; index < texts.size(); ++index) {
        readings.push_back(erasure::HeaderReading{modes[index]->name, texts[index], modes[index]->dialect});
    }

    const std::optional<std::string> erased = erasure::erase_header(*written, header, readings, engine);
    if (!erased.has_value()) {
        return 1;
    }

    // Each mode that read the header reads its erased form as the header with
    // its C++L erased (SPEC.md TU-006, TU-007).
    const std::filesystem::path replacement =
        scratch.path() / ("erased-" + std::filesystem::path(header).filename().string());
    if (!write_scratch_file(replacement, *erased)) {
        std::cerr << "cppl: error: could not write a scratch copy of the erased form of '" << header << "'\n";
        return 1;
    }
    for (std::size_t index = 0; index < readings.size(); ++index) {
        const std::filesystem::path output = scratch.path() / ("erased-" + std::to_string(index) + ".i");
        const ProcessResult result = clang_reads(options, *modes[index], header, &output, &replacement);
        if (!result.started || result.signaled) {
            std::cerr << "cppl: error: " << result.error << "\n";
            return 1;
        }
        const std::optional<std::string> text = result.exit_code == 0 ? read_file(output) : std::nullopt;
        if (!text.has_value()) {
            report(engine, diagnostics::Severity::Error, diagnostics::Category::Internal, whole,
                   "the erased form of '" + header + "' cannot be preprocessed as " + std::string(modes[index]->name),
                   "the header itself is preprocessed in that mode, so its erased form must be (SPEC.md TU-006)");
            return 1;
        }
        if (!erasure::check_erased_reading(header, readings[index], *text, engine)) {
            return 1;
        }
        // What the erased header leaves is ordinary source in every mode that
        // reads it: Clang accepts it there. C++L left that no reading
        // recognizes, which C++L would hand Clang in a unit too, is refused
        // here (SPEC.md TU-007).
        const ProcessResult accepted = clang_reads(options, *modes[index], header, nullptr, &replacement);
        if (!accepted.started || accepted.signaled) {
            std::cerr << "cppl: error: " << accepted.error << "\n";
            return 1;
        }
        if (accepted.exit_code != 0) {
            report(engine, diagnostics::Severity::Error, diagnostics::Category::UnsupportedSemantics, whole,
                   "the erased form of '" + header + "' is not accepted by Clang as " + std::string(modes[index]->name),
                   "an erased header is accepted by the native compiler of every language mode that reads it; a "
                   "header not meant for a mode says so with an '#error' that mode reaches (SPEC.md TU-007, "
                   "TU-008)");
            return 1;
        }
    }

    if (!write_whole(options.emit_erased_header, *erased)) {
        std::cerr << "cppl: error: cannot write the erased header '" << options.emit_erased_header << "'\n";
        return 1;
    }
    return 0;
}

} // namespace cppl::driver::detail
