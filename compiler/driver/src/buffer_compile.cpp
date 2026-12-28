#include "cppl/driver/buffer_compile.hpp"

#include "cppl/artifact/interface.hpp"
#include "cppl/diagnostics/diagnostic.hpp"
#include "cppl/driver/options.hpp"
#include "cppl/driver/process.hpp"
#include "cppl/driver/scratch.hpp"
#include "cppl/frontend/syntax.hpp"
#include "cppl/frontend/token.hpp"
#include "cppl/obligations/interface.hpp"
#include "cppl/source/line_directive.hpp"
#include "domain_preprocessing.hpp"
#include "explain.hpp"
#include "interface_io.hpp"
#include "pipeline.hpp"
#include "target.hpp"

#include <expected>
#include <filesystem>
#include <fstream>
#include <ios>
#include <memory>
#include <optional>
#include <sstream>
#include <string>
#include <string_view>
#include <utility>
#include <vector>

namespace cppl::driver {

namespace {

void report(diagnostics::Engine& engine, diagnostics::Category category, std::string message) {
    diagnostics::Diagnostic diagnostic;
    diagnostic.severity = diagnostics::Severity::Error;
    diagnostic.category = category;
    diagnostic.message = std::move(message);
    engine.report(std::move(diagnostic));
}

void report_internal(diagnostics::Engine& engine, std::string message) {
    report(engine, diagnostics::Category::Internal, std::move(message));
}

std::optional<std::string> read_scratch_file(const std::filesystem::path& path) {
    std::ifstream stream(path, std::ios::binary);
    if (!stream) {
        return std::nullopt;
    }
    std::ostringstream buffer;
    buffer << stream.rdbuf();
    return buffer.str();
}

} // namespace

BufferCompileOutcome compile_buffer(const BufferCompileRequest& request, diagnostics::Engine& engine) {
    BufferCompileOutcome outcome;

    // An isolated scratch directory per call. A buffer compile is not shared
    // across calls the way the CLI's per-input scratch subdirectory is (the
    // LSP recompiles the whole buffer on every meaningful edit), so a fresh
    // temporary directory that is removed when this call returns is simpler
    // and just as safe.
    const ScratchDirectory scratch;
    if (scratch.path().empty()) {
        report_internal(engine,
                        "could not create an isolated compilation directory for '" + request.virtual_path + "'");
        outcome.ok = false;
        return outcome;
    }

    // The virtual path's own filename, so scratch file names stay readable
    // and stable across calls for the same document.
    const std::filesystem::path virtual_path(request.virtual_path);
    std::string stem = virtual_path.filename().string();
    if (stem.empty()) {
        stem = "buffer";
    }

    // The buffer is written under the virtual path's own basename, in the
    // scratch directory, so file names stay readable.
    const std::filesystem::path source_path = scratch.path() / stem;
    if (!write_scratch_file(source_path, source::line_directive(1, request.virtual_path) + request.text)) {
        report_internal(engine, "could not write a scratch copy of '" + request.virtual_path + "'");
        outcome.ok = false;
        return outcome;
    }

    const std::filesystem::path preprocessed_path = scratch.path() / (stem + ".i");

    // A quoted `#include` is looked for first beside the file that writes it.
    // The copy Clang reads is not there, so the document's own directory is
    // searched for quoted includes ahead of any the flags name, as it would be.
    std::vector<std::string> preprocess;
    if (const std::filesystem::path directory = virtual_path.parent_path(); virtual_path.is_absolute()) {
        preprocess.emplace_back("-iquote");
        preprocess.push_back(directory.string());
    }
    preprocess.insert(preprocess.end(), request.clang_arguments.begin(), request.clang_arguments.end());
    const auto macro_arguments = preprocess;
    preprocess.emplace_back("-E");
    preprocess.push_back(source_path.string());
    preprocess.emplace_back("-o");
    preprocess.push_back(preprocessed_path.string());
    preprocess.emplace_back("-w");

    const std::string clang = request.clang.empty() ? std::string{CPPL_DEFAULT_CLANG} : request.clang;
    const Input input = buffer_language(request.virtual_path, request.clang_arguments);
    bool restored = false;
    const ProcessResult preprocessing =
        input.language == Language::Unsupported
            ? run(clang, preprocess)
            : detail::preprocess_domains(clang, preprocess, source_path.string(), preprocessed_path, restored);
    if (!preprocessing.started || preprocessing.signaled) {
        report_internal(engine, "could not run the C++ preprocessor for '" + request.virtual_path +
                                    "': " + preprocessing.error);
        outcome.ok = false;
        return outcome;
    }
    if (preprocessing.exit_code != 0) {
        // Preprocessing itself failed: a malformed #include, an unknown
        // flag, or similar. Clang already wrote the reason to stderr (the
        // LSP process's stderr, never the JSON-RPC stdout channel); report a
        // diagnostic here too so a caller that only looks at the engine
        // still learns something failed, rather than seeing an empty,
        // silently successful result.
        report_internal(engine, "preprocessing '" + request.virtual_path + "' failed (clang exit code " +
                                    std::to_string(preprocessing.exit_code) + ")");
        outcome.ok = false;
        return outcome;
    }

    std::optional<std::string> text = read_scratch_file(preprocessed_path);
    if (!text.has_value()) {
        report_internal(engine, "could not read the preprocessed form of '" + request.virtual_path + "'");
        outcome.ok = false;
        return outcome;
    }
    // The pipeline recognizes the text in place, and the tokens and syntax it
    // returns refer into it, so it lives as long as the outcome that carries
    // them rather than as long as this call.
    outcome.text = std::make_unique<const std::string>(std::move(*text));

    // A buffer whose build compiles it with what this compile is not given is
    // not verified here, since nothing proven here would be what the build
    // proves (SPEC.md ARITH-014). Its names are still resolved.
    const bool stop_after_elaboration = request.stop_after_elaboration || !request.unverifiable.empty();

    // The language the build compiles the document in. A document compiled as
    // C, Objective-C or another language CPPL does not verify is verified in
    // none: its C++L is refused as `cppl` refuses it, and nothing of it is
    // checked as C++ (RFC 0032 CLI-001, CLI-024).
    const bool verifiable = input.language != Language::Unsupported;

    // What other units proved, from the interfaces the build imports into this
    // one, read and checked as the CLI reads them. Only verification consults
    // them, so a compile that stops after elaboration reads none.
    obligations::Imports imports;
    if (!request.import_interfaces.empty() && !stop_after_elaboration && verifiable) {
        // The language mode is taken as the CLI takes it, so an interface
        // verified in another is refused here as it is there (SPEC.md
        // TUBOUND-005, RFC 0032 CLI-020).
        const std::expected<artifact::Configuration, std::string> configuration =
            detail::compared_configuration(clang, request.clang_arguments, input.language);
        if (configuration) {
            imports = detail::read_imports(request.import_interfaces, *configuration, engine);
        } else {
            report(engine, diagnostics::Category::VerificationInterface,
                   "cannot use the verification interfaces this unit imports: " + configuration.error());
        }
    }

    detail::PipelineRequest pipeline_request;
    pipeline_request.preprocessed_text = *outcome.text;
    pipeline_request.original_path = request.virtual_path;
    pipeline_request.original_text = request.text;
    pipeline_request.retain_written = [&outcome](frontend::TokenStream&& stream, frontend::Syntax&& syntax) {
        outcome.tokens = std::make_unique<frontend::TokenStream>(std::move(stream));
        outcome.syntax = std::make_unique<frontend::Syntax>(std::move(syntax));
    };
    pipeline_request.scratch = scratch.path();
    pipeline_request.stem = stem;
    pipeline_request.clang = clang;
    pipeline_request.clang_arguments = request.clang_arguments;
    pipeline_request.library_macros = [&] {
        return detail::unit_macros(clang, macro_arguments, input.type, source_path.string());
    };
    pipeline_request.language = input.language;
    // A document named as a file `cppl` does not read may be Objective-C,
    // whose `@` words are never C++L; in C, which has no `@` word, none is
    // taken for C++L either.
    pipeline_request.objective_c_words = input.type.empty() || reads_objective_c(input);
    pipeline_request.stop_after_elaboration = stop_after_elaboration;
    pipeline_request.imports = &imports;
    // An editor shows the goal a proof statement is given where it stands.
    pipeline_request.record_proof_states = true;
    pipeline_request.record_coverage = request.record_coverage;
    if (!verifiable) {
        pipeline_request.reject_if_cppl =
            [&input](const frontend::Syntax&) -> std::optional<detail::PipelineRequest::Rejection> {
            return detail::unsupported_language(input);
        };
    }
    // The LSP has no later "real compile" step of its own, unlike the CLI,
    // so a document with no C++L syntax at all still needs Clang's own
    // diagnostics to reach the editor (README.md: "Ordinary C++ remains
    // ordinary C++"). One its build compiles in another language is not C++'s
    // to check.
    pipeline_request.check_ordinary_cpp_with_clang = verifiable;
    // The LSP never asks for the runtime projection to be written anywhere
    // observable: it only wants diagnostics.

    detail::PipelineOutcome result = detail::run_pipeline(pipeline_request, engine);
    // Said only of a buffer with something to verify: ordinary C++ is compiled
    // as it always is.
    if (!request.unverifiable.empty() && result.has_cppl) {
        report(engine, diagnostics::Category::UnsupportedSemantics,
               "'" + request.virtual_path + "' is not verified in the editor: " + request.unverifiable +
                   ", so what it would verify is not what its build verifies");
    }
    outcome.has_cppl = result.has_cppl;
    if (!outcome.tokens) {
        outcome.tokens = std::move(result.tokens);
        outcome.syntax = std::move(result.syntax);
    }
    outcome.subject_states = std::move(result.subject_states);
    outcome.names = std::move(result.names);
    outcome.verified = result.verified;
    outcome.obligations = std::move(result.obligations);
    outcome.claims = std::move(result.claims);
    outcome.coverage = std::move(result.coverage);
    return outcome;
}

std::string check_json(const BufferCompileOutcome& outcome, const diagnostics::Engine& engine) {
    detail::Results results;
    results.add(outcome.obligations, outcome.claims);
    results.complete = detail::complete_results(engine);
    Options options;
    options.command = Command::Check;
    std::ostringstream out;
    // Only `cppl explain` selects obligations, so a check lists them all.
    static_cast<void>(detail::print_json(results, engine, options, out));
    return out.str();
}

} // namespace cppl::driver
