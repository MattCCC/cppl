#include "cppl/driver/driver.hpp"

#include "arguments.hpp"
#include "coverage.hpp"
#include "cppl/artifact/interface.hpp"
#include "cppl/diagnostics/diagnostic.hpp"
#include "cppl/driver/buffer_compile.hpp"
#include "cppl/driver/coverage.hpp"
#include "cppl/driver/crash.hpp"
#include "cppl/driver/memory_safety.hpp"
#include "cppl/driver/options.hpp"
#include "cppl/driver/process.hpp"
#include "cppl/driver/scratch.hpp"
#include "cppl/driver/trust_report.hpp"
#include "cppl/frontend/syntax.hpp"
#include "cppl/obligations/interface.hpp"
#include "cppl/obligations/law_exchange.hpp"
#include "cppl/obligations/obligation.hpp"
#include "cppl/obligations/trust.hpp"
#include "cppl/source/location.hpp"
#include "domain_preprocessing.hpp"
#include "explain.hpp"
#include "header_erasure.hpp"
#include "help.hpp"
#include "interface_io.hpp"
#include "library_binding.hpp"
#include "link_binding.hpp"
#include "memory_safety_report.hpp"
#include "native_files.hpp"
#include "one_step_link.hpp"
#include "pipeline.hpp"
#include "pipeline_diagnostics.hpp"
#include "profile_artifacts.hpp"
#include "profile_domain.hpp"
#include "proof_cache_io.hpp"
#include "shared_definitions.hpp"
#include "target.hpp"
#include "trust_report_text.hpp"
#include "version.hpp"
#include "withdrawal.hpp"

#include <algorithm>
#include <cstddef>
#include <cstdlib>
#include <expected>
#include <filesystem>
#include <fstream>
#include <iostream>
#include <map>
#include <optional>
#include <set>
#include <sstream>
#include <string>
#include <string_view>
#include <system_error>
#include <utility>
#include <vector>

namespace cppl::driver {

namespace {

using detail::base_arguments;
using detail::compile_arguments;
using detail::dependency_output;
using detail::response_file;

struct UnitOutcome {
    bool failed = false;
    bool has_cppl = false;
    int exit_code = 0;
    detail::RuntimeProgram runtime;
    std::string analyzed;
    // The triple that program is compiled for. Empty where it is not known.
    std::string target;
    // What the unit's verification interface records (SPEC.md TUBOUND-002).
    std::vector<std::string> files;
    std::vector<artifact::Entry> exported;
    obligations::ExportedLaws laws;
    // Every record of another unit the unit's claims rest on (SPEC.md BIND-003).
    std::vector<artifact::Dependency> relies;
    // What became of each obligation, for `cppl prove` and `cppl explain`.
    std::vector<ObligationRecord> obligations;
    std::vector<ClaimRecord> claims;
    // The unit's law coverage, for `cppl check --cppl-coverage`, once its
    // claims were verified.
    std::optional<LawCoverage> coverage;
};

void report(diagnostics::Engine& engine, diagnostics::Category category, std::string message,
            source::SourceLocation location = {}, std::string note = {}) {
    diagnostics::Diagnostic diagnostic;
    diagnostic.severity = diagnostics::Severity::Error;
    diagnostic.category = category;
    diagnostic.message = std::move(message);
    diagnostic.location = std::move(location);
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

// Why a unit is refused whose compile would lose an option of the build: Clang's
// driver gives what `-Wp,` and `-Xpreprocessor` hand on to the entire compile of
// a source, whatever it is, and to no compile of preprocessed text.
detail::PipelineRequest::Rejection lost_option(const Input& input, const HandedOption& handed) {
    return {"'" + input.path + "' is compiled from its preprocessed text, and '" + handed.option + "', which '" +
                handed.written + "' hands to the compiler, would not reach that compile (COMPAT-ARGS-001)",
            "write '" + handed.option + "' itself where the Clang driver has it, or '-Xclang " + handed.option +
                "', which reaches every compile"};
}

UnitOutcome compile_unit(const Options& options, const Input& input, const std::filesystem::path& scratch_root,
                         const obligations::Imports& imports, diagnostics::Engine& engine, TrustSummary& summary,
                         detail::ProofCache& cache) {
    UnitOutcome outcome;
    const Stage compiling{"compiling", input.path.c_str()};

    const std::filesystem::path scratch = scratch_directory(scratch_root, input.path);
    if (scratch.empty()) {
        report(engine, diagnostics::Category::Internal,
               "could not create the scratch directory for '" + input.path + "'");
        outcome.failed = true;
        return outcome;
    }
    const std::string stem = std::filesystem::path(input.path).filename().string();
    const std::filesystem::path preprocessed_path = scratch / (stem + ".i");

    // CPPL reads the translation unit after preprocessing, so macros are
    // already expanded and constructs written in headers are visible
    // (SPEC.md 3.2). It is preprocessed in the language Clang compiles it in,
    // named for it alone (RFC 0032 CLI-001).
    std::vector<std::string> preprocess = base_arguments(options);
    if (detail::verbose(options)) {
        preprocess.emplace_back("-v");
    }
    preprocess.emplace_back("-E");
    preprocess.emplace_back("-x");
    preprocess.push_back(input.type);
    const std::vector<std::string> dependencies = dependency_output(options, input);
    preprocess.insert(preprocess.end(), dependencies.begin(), dependencies.end());
    preprocess.push_back(input.path);
    preprocess.emplace_back("-o");
    preprocess.push_back(preprocessed_path.string());
    preprocess.emplace_back("-w");

    const Stage preprocessing_stage{"preprocessing"};
    bool restored = false;
    const ProcessResult preprocessing =
        input.language == Language::Unsupported
            ? run(options.clang, preprocess)
            : detail::preprocess_domains(options.clang, preprocess, input.path, preprocessed_path, restored);
    // A preprocessor that died from a signal wrote no reason to stderr, so
    // unlike an ordinary non-zero status it needs one reported here, and its
    // `128 + signal` must not become this process's own exit status.
    if (!preprocessing.started || preprocessing.signaled) {
        report(engine, diagnostics::Category::Internal, preprocessing.error);
        outcome.failed = true;
        return outcome;
    }
    if (preprocessing.exit_code != 0) {
        // Clang has already reported the reason on stderr.
        outcome.failed = true;
        outcome.exit_code = preprocessing.exit_code;
        return outcome;
    }

    const std::optional<std::string> text = read_file(preprocessed_path);
    if (!text.has_value()) {
        report(engine, diagnostics::Category::Internal, "could not read the preprocessed form of '" + input.path + "'");
        outcome.failed = true;
        return outcome;
    }

    const Stage recognizing_stage{"recognizing the C++L syntax"};
    detail::PipelineRequest request;
    request.preprocessed_text = *text;
    request.original_path = input.path;
    request.scratch = scratch;
    request.stem = stem;
    request.clang = options.clang;
    request.clang_arguments = base_arguments(options);
    request.library_macros = [&] {
        return detail::unit_macros(options.clang, request.clang_arguments, input.type, input.path);
    };
    request.language = input.language;
    request.objective_c_words = reads_objective_c(input);
    request.profile = options.profile;
    request.emit = {options.emit_projection, options.emit_evidence, !options.emit_interface.empty(),
                    detail::emits_module_interface(options)};
    request.imports = &imports;
    request.record_proof_states = options.command == Command::Explain;
    request.record_dependencies =
        options.trust_report || !options.emit_trust_report.empty() || options.command == Command::TrustReport;
    request.record_coverage = options.coverage;
    request.search_cache = cache.search();
    // A header, or a unit compiled in a language CPPL does not verify, cannot
    // be told apart from one containing no C++L until recognition has run,
    // which the shared pipeline already does; this hook rejects those cases
    // from its result instead of recognizing the text a second time.
    const std::optional<std::string> response = response_file(options);
    const std::optional<HandedOption> handed = handed_options(options.arguments).other;
    request.reject_if_cppl = [&input, &response,
                              &handed](const frontend::Syntax&) -> std::optional<detail::PipelineRequest::Rejection> {
        // Clang compiles it as C, Objective-C or another language, so none of
        // its C++L is read as C++ (RFC 0032 CLI-001).
        if (input.language == Language::Unsupported) {
            return detail::unsupported_language(input);
        }
        if (input.is_header) {
            return detail::PipelineRequest::Rejection{
                "'" + input.path + "' contains C++L constructs and is being compiled directly",
                "include the header from a source file so its constructs are verified there"};
        }
        // Whatever the file holds, the program is compiled with it and the
        // analysis would be made without it (SPEC.md ARITH-014).
        if (response.has_value()) {
            return detail::PipelineRequest::Rejection{
                "'" + input.path + "' is not verified: its command line reads arguments from the response file '" +
                    *response + "'",
                "the Clang driver compiles the program with the arguments the file holds, and libclang, which makes "
                "the analysis a proof is about, does not read it; write them on the command line"};
        }
        if (handed.has_value()) {
            return lost_option(input, *handed);
        }
        return std::nullopt;
    };

    detail::PipelineOutcome result = detail::run_pipeline(request, engine);
    outcome.has_cppl = result.has_cppl || restored;
    outcome.runtime = {result.runtime_path, result.loops_may_not_end};
    outcome.target = std::move(result.target);
    if (restored && !result.has_cppl) {
        if (handed.has_value()) {
            const detail::PipelineRequest::Rejection lost = lost_option(input, *handed);
            report(engine, diagnostics::Category::UnsupportedSemantics, lost.message, {}, lost.note);
            outcome.failed = true;
            return outcome;
        }
        // It holds nothing to analyze, so nothing has asked for its target.
        if (const auto target = detail::compile_target(options.clang, request.clang_arguments, input.language)) {
            outcome.target = target->effective;
        }
        // Named after the source, as the runtime program of any unit is, since
        // Clang names side files after it.
        const std::filesystem::path runtime = scratch / (std::filesystem::path(stem).stem().string() + ".ii");
        std::error_code error;
        std::filesystem::copy_file(preprocessed_path, runtime, std::filesystem::copy_options::overwrite_existing,
                                   error);
        outcome.runtime.path = error ? preprocessed_path.string() : runtime.string();
    }
    outcome.failed = result.failed;
    outcome.files = result.files;
    outcome.exported = result.exported;
    outcome.laws = std::move(result.laws);
    if (!outcome.failed) {
        detail::warn_omitted_laws(outcome.laws.omitted, engine);
    }
    outcome.relies = detail::relied_records(result.counters.closure);
    outcome.obligations = result.obligations;
    outcome.claims = result.claims;
    // A unit without C++L states no claim and has no entry. One refused before
    // its claims were verified has no coverage, and the report says it is
    // incomplete.
    if (request.record_coverage && (result.verified || (!result.has_cppl && !result.failed))) {
        outcome.coverage = std::move(result.coverage);
    }
    summary.imports.insert(summary.imports.end(), result.counters.closure.imports.begin(),
                           result.counters.closure.imports.end());

    summary.laws += result.counters.laws;
    summary.proven += result.counters.proven;
    summary.contracts_proven += result.counters.contracts_proven;
    summary.partial_contracts_proven += result.counters.partial_contracts_proven;
    summary.loop_invariants_proven += result.counters.loop_invariants_proven;
    summary.loop_measures_proven += result.counters.loop_measures_proven;
    summary.call_measures_proven += result.counters.call_measures_proven;
    summary.omitted_cases_proven += result.counters.omitted_cases_proven;
    summary.impossible_paths_proven += result.counters.impossible_paths_proven;
    summary.call_preconditions_proven += result.counters.call_preconditions_proven;
    summary.defined_operations_proven += result.counters.defined_operations_proven;
    summary.proven_by_written_proof += result.counters.proven_by_written_proof;
    summary.proofs_proven += result.counters.proofs_proven;
    summary.unresolved += result.counters.unresolved;

    // A law's identity is only meaningful within the unit that declares it, so
    // whether anything rests on it is decided here, before units are merged.
    const obligations::TrustClosure& closure = result.counters.closure;
    for (const obligations::TrustedPremise& assumption : closure.assumptions) {
        const bool used = std::ranges::any_of(closure.claims, [&assumption](const obligations::ClaimClosure& claim) {
            return std::ranges::contains(claim.premises, assumption.law, &obligations::TrustedPremise::law);
        });
        summary.trusted.push_back(ReportedAssumption{assumption, used});
    }
    for (auto& claim : result.counters.closure.claims) {
        if (request.record_dependencies && !result.failed) {
            for (auto& index : claim.evidence_indices) {
                if (index >= result.proof_graph.size() || !result.proof_graph[index].evidence) {
                    report(engine, diagnostics::Category::Internal, "a claim has no corresponding checked proof");
                    outcome.failed = true;
                    return outcome;
                }
                index += summary.proof_graph.size();
            }
        }
        summary.claims.push_back(std::move(claim));
    }
    for (auto& node : result.proof_graph)
        summary.proof_graph.push_back(std::move(node));
    summary.runtime_sites.insert(summary.runtime_sites.end(), closure.runtime_sites.begin(),
                                 closure.runtime_sites.end());
    summary.memory_trusted.insert(summary.memory_trusted.end(), closure.memory_assumptions.begin(),
                                  closure.memory_assumptions.end());
    summary.unsafe.insert(summary.unsafe.end(), result.counters.unsafe_boundaries.begin(),
                          result.counters.unsafe_boundaries.end());

    // Under a memory safety profile every unit is in the domain, ordinary C++
    // as much as C++L, and what is scanned is what Clang compiles for it
    // (RFC 0031 MSP-041).
    outcome.analyzed = outcome.has_cppl ? outcome.runtime.path : preprocessed_path.string();
    if ((summary.memory_safety.has_value() || request.record_dependencies) && !outcome.failed) {
        const Stage scanning{"scanning the runtime domain"};
        Domain ordinary;
        BoundaryScan* boundaries = nullptr;
        if (request.record_dependencies)
            boundaries = &summary.boundary_scans.emplace_back(BoundaryScan{input.path});
        detail::scan_unit(options, input, outcome.analyzed, result.counters.unsafe_boundaries,
                          summary.memory_safety ? summary.memory_safety->domain : ordinary,
                          summary.memory_safety ? std::string_view(result.runtime_digest) : std::string_view{},
                          boundaries, result.profile_inputs);
    }

    return outcome;
}

bool has_implicit_c_source(const Options& options) {
    for (std::size_t slot = 0; slot < options.positional.size(); ++slot) {
        const auto& type = options.positional_type[slot];
        const auto& path = options.arguments[options.positional[slot]];
        if (type.empty() && (path.ends_with(".c") || path.ends_with(".i"))) {
            return true;
        }
    }
    return false;
}

// `-w` silences CPPL's warnings as it silences Clang's (SPEC.md WORD-018). An
// error is never silenced.
void print_diagnostics(const diagnostics::Engine& engine, const Options& options) {
    const bool silenced = silences_warnings(options.arguments);
    for (const diagnostics::Diagnostic& diagnostic : engine.diagnostics()) {
        if (silenced && diagnostic.severity == diagnostics::Severity::Warning) {
            continue;
        }
        std::cerr << diagnostics::render(diagnostic) << "\n";
    }
}

} // namespace

int run_driver(int argc, const char* const* argv) {
    Options options = parse(argc, argv);

    if (options.help) {
        std::cout << detail::help_text(options.command);
        return 0;
    }

    if (!options.errors.empty()) {
        for (const std::string& error : options.errors) {
            std::cerr << "cppl: error: " << error << "\n";
        }
        return 1;
    }

    // What this compiler's verification results are bound to (SPEC.md
    // TUBOUND-005). `--version` is Clang's answer, and CPPL's version after it.
    if (options.version) {
        return detail::print_version(options.clang, base_arguments(options), options.standard);
    }

    // A memory safety profile decides a claim about what a command compiles,
    // and is never silently ignored by one that hands its arguments to Clang
    // unread or compiles nothing (RFC 0031 MSP-001).
    if (options.profile != Policy::Ordinary && (options.passthrough || !options.emit_erased_header.empty())) {
        std::cerr << "cppl: error: '--cppl-profile=" << describe(options.profile)
                  << "' decides a memory-safety claim about what a command compiles, and this command "
                  << (options.passthrough ? "hands its arguments to Clang without compiling a unit"
                                          : "writes an erased header and compiles nothing")
                  << "\n";
        return 1;
    }

    // A shared header's erased form is written by a command of its own, which
    // verifies and compiles nothing (SPEC.md TU-005).
    if (!options.emit_erased_header.empty()) {
        diagnostics::Engine engine;
        const int status = detail::emit_erased_header(options, engine);
        print_diagnostics(engine, options);
        return status;
    }

    // What a trust report records the build by: the options as they were given,
    // before the next step adds its own.
    const std::vector<std::string> given = base_arguments(options);

    // `cppl check`, `prove`, `explain` and `trust-report` verify every unit and
    // write nothing.
    if (const std::optional<std::string> refused = detail::restrict_to_verification(options)) {
        std::cerr << "cppl: error: " << *refused << "\n";
        return 1;
    }

    // SPEC: FFI-001, FFI-003, TUBOUND-002. A .cpp input selected as C
    // is read only to reject C++L constructs. It cannot confer a C++
    // configuration on a native object. A pure link still binds imports.
    const bool implicit_c = has_implicit_c_source(options);
    const bool explicit_c = std::ranges::any_of(options.positional_type, [](const std::string& type) {
        return type == "c" || type == "c-header" || type == "cpp-output";
    });
    const bool native_only =
        options.inputs.empty() ? implicit_c || explicit_c : std::ranges::all_of(options.inputs, [](const Input& input) {
            return input.language == Language::Unsupported;
        });
    const bool uses_verification =
        !options.emit_interface.empty() || !options.emit_trust_report.empty() || !options.emit_evidence.empty() ||
        !options.emit_projection.empty() || !options.import_interfaces.empty() ||
        (options.trust_report && options.inputs.empty()) || options.command != Command::Build;
    if (native_only && uses_verification) {
        detail::withdraw_artifacts(options);
        std::cerr << "cppl: error: native inputs alone cannot import C++L contracts or produce verification "
                     "artifacts; compile a C++ or Objective-C++ unit, or link the native objects separately\n";
        return 1;
    }

    // An interface records what one unit proved, so it is written for a command
    // that compiles exactly one (SPEC.md TUBOUND-002), or for a link that
    // builds a library from units that did, each with its interface (BIND-002).
    std::optional<detail::LibraryOutput> library;
    if (!options.emit_interface.empty() && !options.passthrough && options.inputs.empty() && !options.compile_only) {
        std::expected<detail::LibraryOutput, std::string> written = detail::library_written(options);
        if (!written || options.import_interfaces.empty()) {
            std::cerr << "cppl: error: '--cppl-emit-interface' on a link records the interface of the library it "
                         "builds from the interfaces it imports, and "
                      << (written ? std::string("this command imports none") : written.error()) << "\n";
            return 1;
        }
        library = std::move(*written);
    } else if (!options.emit_interface.empty() && (options.passthrough || options.inputs.size() != 1)) {
        std::cerr << "cppl: error: '--cppl-emit-interface' records the verification interface of one translation "
                     "unit, and this command compiles "
                  << (options.passthrough ? std::string("none") : std::to_string(options.inputs.size())) << "\n";
        return 1;
    }

    // Each record is bound to the object the command writes, so the command
    // must write one, named in one spelling (SPEC.md BIND-001).
    std::filesystem::path object;
    if (!options.emit_interface.empty() && !library.has_value()) {
        std::expected<std::filesystem::path, std::string> written = detail::object_written(options);
        if (!written) {
            std::cerr << "cppl: error: '--cppl-emit-interface' binds each record to the object this command writes, "
                         "and "
                      << written.error() << "\n";
            return 1;
        }
        object = std::move(*written);
    }

    // A trust report says what a compile established, so it is written for a
    // command that compiles something (TRUST.md 36.2).
    if (!options.emit_trust_report.empty() && (options.passthrough || options.inputs.empty())) {
        std::cerr << "cppl: error: '--cppl-emit-trust-report' records what a compile verified, and this command "
                     "compiles nothing\n";
        return 1;
    }

    // A command under a memory safety profile that compiles no unit still
    // links or compiles what it is given, and the policy is never silently
    // ignored there (RFC 0031 MSP-043).
    if (options.profile != Policy::Ordinary && options.inputs.empty() && !options.positional.empty()) {
        diagnostics::Engine engine;
        Domain domain;
        domain.policy = options.profile;
        domain.requested = options.profile_requests;
        detail::close_domain(options, TrustSummary{}, domain);
        static_cast<void>(detail::decide(domain, engine));
        print_diagnostics(engine, options);
        if (engine.has_errors()) {
            return 1;
        }
    }

    // A link cppl drives relies on the records it imports only once each is
    // bound to an input it links, checked before anything is linked; a library
    // it builds is then bound to the records of its units (SPEC.md BIND-002,
    // BIND-004 to BIND-006).
    if (!options.passthrough && options.inputs.empty() && !options.compile_only && !options.import_interfaces.empty()) {
        return detail::run_bound_link(options, library);
    }

    // clang++ treats untyped .c and .i as C++. A native build may
    // also contain a .cpp selected as C that we must first inspect.
    // Add the mode only to the final invocation, before any explicit
    // driver option, without moving input positions in Options.
    const auto run_compiler = [&](std::vector<std::string> arguments) {
        if (native_only && implicit_c && is_c_standard(options.standard)) {
            arguments.insert(arguments.begin(), "--driver-mode=gcc");
        }
        return run(options.clang, arguments);
    };
    if (options.passthrough || options.inputs.empty()) {
        const ProcessResult result = run_compiler(options.arguments);
        if (!result.started || result.signaled) {
            std::cerr << "cppl: error: " << result.error << "\n";
            return 1;
        }
        if (result.exit_code == 0) {
            detail::name_version(options);
        }
        return result.exit_code;
    }

    // A unit that is not verified this time leaves no interface, trust report
    // or proof evidence of an earlier compile behind claiming that it was.
    const auto fail_with = [&options](int status) {
        detail::withdraw_artifacts(options);
        if (options.command == Command::TrustReport) {
            std::cerr << "cppl: error: no trust report: what this command was given does not verify and compile\n";
        }
        return status;
    };

    // A command that compiles units and links them sees what it links, so it
    // relies on the interfaces it imports only where its own link is validated
    // (SPEC.md BIND-004).
    const bool one_step = detail::links_in_one_step(options);
    if (one_step) {
        if (const std::optional<std::string> refused = detail::one_step_problem(options)) {
            std::cerr << "cppl: error: " << *refused << "\n";
            return fail_with(1);
        }
    }

    const ScratchDirectory scratch;
    if (scratch.path().empty()) {
        std::cerr << "cppl: error: could not create an isolated compilation directory\n";
        return fail_with(1);
    }

    // The configuration an interface is bound to, needed only when one is
    // written or read (SPEC.md TUBOUND-005), and recorded by a trust report as
    // the build its claims were established by (TRUST.md Annex C.1).
    std::optional<artifact::Configuration> configuration;
    const bool prints_document = options.command == Command::TrustReport && options.json_diagnostics;
    if (!options.emit_interface.empty() || !options.import_interfaces.empty() || !options.emit_trust_report.empty() ||
        prints_document) {
        // One configuration names one language mode, so the units it binds
        // are all compiled in it: C++ or Objective-C++, never both (RFC 0032
        // CLI-020).
        std::set<Language> languages;
        for (const Input& input : options.inputs) {
            if (input.language != Language::Unsupported) {
                languages.insert(input.language);
            }
        }
        if (languages.empty()) {
            std::cerr << "cppl: error: no C++ or Objective-C++ language mode for verification\n";
            return fail_with(1);
        }
        if (languages.size() > 1) {
            std::cerr << "cppl: error: "
                      << (!options.import_interfaces.empty()   ? "'--cppl-import-interface'"
                          : !options.emit_interface.empty()    ? "'--cppl-emit-interface'"
                          : !options.emit_trust_report.empty() ? "'--cppl-emit-trust-report'"
                                                               : "'cppl trust-report --cppl-json'")
                      << " binds what is proven to one language mode, and this command compiles units both as C++ "
                         "and as Objective-C++; compile each language's units in a command of its own\n";
            return fail_with(1);
        }
        // A consumer compares the verifier semantics and toolchain. The
        // executable digest is provenance only, needed when emitting a record.
        const auto configure = options.emit_interface.empty() && options.emit_trust_report.empty() && !prints_document
                                   ? detail::compared_configuration
                                   : detail::current_configuration;
        std::expected<artifact::Configuration, std::string> current =
            configure(options.clang, options.command == Command::TrustReport ? given : base_arguments(options),
                      *languages.begin());
        if (!current) {
            std::cerr << "cppl: error: " << current.error() << "\n";
            return fail_with(1);
        }
        configuration = std::move(*current);
    }

    diagnostics::Engine engine;
    TrustSummary summary;
    if (options.profile != Policy::Ordinary) {
        summary.memory_safety.emplace();
        summary.memory_safety->domain.policy = options.profile;
        summary.memory_safety->domain.requested = options.profile_requests;
    }
    detail::ProofCache cache(options);
    detail::RuntimePrograms replacements;
    std::vector<std::string> programs;
    // What those are compiled for: one target, as one list of options holds for all.
    std::string target;
    detail::Results results;
    std::vector<detail::UnitCoverage> coverage;
    int failure_exit_code = 1;
    bool failed = false;

    const obligations::Imports imports = configuration.has_value()
                                             ? detail::read_imports(options.import_interfaces, *configuration, engine)
                                             : obligations::Imports{};
    // Each interface the compile imports, once however often it is named, so
    // a report says so even when no claim rests on what it records.
    std::set<std::filesystem::path> imported_interfaces;
    for (const std::string& path : options.import_interfaces) {
        std::error_code error;
        const std::filesystem::path absolute = std::filesystem::absolute(path, error);
        imported_interfaces.insert((error ? std::filesystem::path(path) : absolute).lexically_normal());
    }
    summary.interfaces_imported = imported_interfaces.size();

    std::vector<std::string> files;
    std::vector<artifact::Entry> exported;
    obligations::ExportedLaws laws;
    std::vector<artifact::Dependency> relies;
    // What each unit relies on, by its place in Options::arguments, for a
    // link the same command validates.
    std::map<std::size_t, std::vector<artifact::Dependency>> relied;
    // A command that only verifies reports every unit, so each unit is verified
    // with diagnostics of its own, as if it were compiled alone, and they are
    // gathered after it. A build stops at the first unit that fails, and so
    // does a command whose imported interfaces already failed.
    const bool separately = options.command != Command::Build && !engine.has_errors();
    for (const Input& input : options.inputs) {
        if (input.language == Language::ObjectiveCpp)
            summary.objective_cpp_units.push_back(input.path);
        diagnostics::Engine own;
        diagnostics::Engine& unit_engine = separately ? own : engine;
        UnitOutcome outcome = compile_unit(options, input, scratch.path(), imports, unit_engine, summary, cache);
        for (const diagnostics::Diagnostic& diagnostic : own.diagnostics()) {
            engine.report(diagnostic);
        }
        results.add(outcome.obligations, outcome.claims);
        if (outcome.coverage.has_value()) {
            coverage.push_back(detail::UnitCoverage{input.path, std::move(*outcome.coverage)});
        }
        if (outcome.failed) {
            failed = true;
            if (outcome.exit_code != 0) {
                failure_exit_code = outcome.exit_code;
            }
            // A build stops at the first unit that fails. A command that only
            // verifies goes on, so it reports every unit's obligations.
            if (options.command == Command::Build) {
                break;
            }
            continue;
        }
        if (outcome.has_cppl && !outcome.runtime.path.empty()) {
            replacements.emplace(input.argument_index, outcome.runtime);
            target = std::move(outcome.target);
        }
        files = std::move(outcome.files);
        programs.push_back(std::move(outcome.analyzed));
        exported = std::move(outcome.exported);
        laws = std::move(outcome.laws);
        if (one_step) {
            relied.emplace(input.argument_index, outcome.relies);
        }
        relies = std::move(outcome.relies);
    }

    // The claim of a profile build, decided once every unit is in its domain
    // (RFC 0031 MSP-038). A Rejected one is an error, and the compile fails.
    if (summary.memory_safety.has_value() && !failed) {
        detail::close_domain(options, summary, summary.memory_safety->domain);
        Domain& domain = summary.memory_safety->domain;
        if (domain.scope != Scope::Modular && domain.exclusions.empty()) {
            if (const auto problem = detail::shared_definition_problem(options, programs, scratch.path(), target)) {
                domain.exclusions.push_back(Exclusion{"the link", *problem + " (SPEC.md MEM-043)", {}, false});
            }
        }
        summary.memory_safety->claim = detail::decide(summary.memory_safety->domain, engine);
        summary.memory_safety->decided = true;
    } else if (!failed && options.command == Command::Build && !options.compile_only && !one_step &&
               !replacements.empty()) {
        if (const auto problem = detail::shared_definition_problem(options, programs, scratch.path(), target)) {
            report(engine, diagnostics::Category::UnsupportedSemantics, *problem);
        }
    }

    print_diagnostics(engine, options);
    cache.finish();

    // What `cppl prove` and `cppl explain` report, whether or not every unit
    // was verified: the verdicts are the kernel's, copied after it decided. An
    // error that is no obligation's refusal left something out of them.
    results.complete = std::ranges::none_of(engine.diagnostics(), [](const diagnostics::Diagnostic& diagnostic) {
        return diagnostic.severity == diagnostics::Severity::Error && !diagnostic.proof.has_value();
    });
    bool selected = true;
    if (options.coverage) {
        // Coverage describes what was verified and never changes whether it was.
        (options.json_diagnostics ? detail::print_coverage_json : detail::print_coverage)(coverage, results.complete,
                                                                                          std::cout);
        if (!std::cout) {
            return fail_with(1);
        }
    } else if (options.json_diagnostics && !prints_document) {
        selected = detail::print_json(results, engine, options, std::cout);
        if (!selected) {
            std::cerr << "cppl: error: no obligation '" << options.obligation << "' was verified by this command\n";
        }
        if (!std::cout) {
            return fail_with(1);
        }
    } else if (options.command == Command::Prove) {
        detail::print_proof_status(results, std::cout);
        if (summary.memory_safety.has_value()) {
            detail::print_memory_safety_status(*summary.memory_safety, std::cout);
        }
    } else if (options.command == Command::Explain) {
        selected = detail::print_explanations(results, options.obligation, std::cout);
        if (!selected) {
            std::cerr << "cppl: error: no obligation '" << options.obligation << "' was verified by this command\n";
        }
    }

    if (failed || engine.has_errors()) {
        return fail_with(failure_exit_code);
    }
    if (!selected) {
        return 1;
    }
    // Let an unsupported language diagnose any C++L constructs first.
    if (native_only && options.trust_report) {
        std::cerr << "cppl: error: a native input alone cannot produce a CPPL trust report\n";
        return fail_with(1);
    }

    // Where the command's own link is validated, the report is printed once it
    // was, and says so.
    if (options.trust_report && options.command != Command::TrustReport && !one_step) {
        detail::print_trust_report(options, summary);
    }

    // The verified program is the program compiled: the runtime projection is
    // handed to Clang, already preprocessed, an Objective-C++ unit's through an
    // overlay under its own name (RFC 0032 CLI-010).
    const std::optional<std::string> overlay = detail::runtime_overlay(options, replacements);
    const std::filesystem::path overlay_path = scratch.path() / "runtime.vfs.json";
    if (!overlay.has_value() || (!overlay->empty() && !write_scratch_file(overlay_path, *overlay))) {
        std::cerr << "cppl: error: could not write the overlay naming each Objective-C++ unit's runtime program\n";
        return fail_with(1);
    }
    const std::string overlay_file = overlay->empty() ? std::string{} : overlay_path.string();

    const Stage compiling{"running the C++ compiler"};
    if (one_step) {
        if (const int status = detail::run_one_step_link(options, replacements, programs, overlay_file, target, relied,
                                                         scratch.path(), summary);
            status != 0) {
            return fail_with(status);
        }
    } else {
        const ProcessResult result = run_compiler(compile_arguments(options, replacements, overlay_file, target));
        // A signalled compiler is reported, not impersonated. Returning its
        // `128 + signal` as this process's own status is indistinguishable from
        // `cppl` itself crashing, so the crash report never runs and a build
        // system sees a silent fault with no reason attached (`AGENTS.md` 23).
        if (!result.started || result.signaled) {
            std::cerr << "cppl: error: " << result.error << "\n";
            return fail_with(1);
        }
        if (result.exit_code != 0) {
            return fail_with(result.exit_code);
        }
    }

    // `cppl trust-report` prints one report, and only of what verified and what
    // Clang then checked whole, as `--cppl-emit-trust-report` writes one.
    if (options.command == Command::TrustReport) {
        if (prints_document && configuration.has_value()) {
            const std::expected<BuildRecord, std::string> build = detail::build_record(*configuration, options.clang);
            if (!build) {
                std::cerr << "cppl: error: cannot record the build in the trust report: " << build.error() << "\n";
                return fail_with(1);
            }
            std::cout << render_trust_report(summary, *build);
        } else {
            detail::print_trust_report(options, summary);
        }
        std::cout.flush();
        if (!std::cout) {
            return fail_with(1);
        }
    }

    // Written only now, once the unit is verified and its object produced, so
    // an interface never describes a build that did not complete (SPEC.md
    // TUBOUND-002).
    if (!options.emit_interface.empty() && configuration.has_value()) {
        artifact::Interface recorded;
        recorded.configuration = *configuration;
        std::error_code error;
        recorded.unit = std::filesystem::absolute(options.inputs.front().path, error).lexically_normal().string();
        // Line markers name every file text was read from but not a resource
        // `#embed` reads, so the interface is bound to the files Clang lists as
        // read as well: an edit to any of them makes it stale (TRUST.md
        // TCB-XTU-008). The unit is read in its own language, as it was
        // preprocessed (RFC 0032 CLI-001).
        std::vector<std::string> reading = base_arguments(options);
        reading.insert(reading.end(), {"-x", options.inputs.front().type});
        const std::expected<std::vector<std::string>, std::string> read =
            detail::files_read(options.clang, reading, options.inputs.front().path, false, scratch.path());
        if (!read) {
            std::cerr << "cppl: error: cannot record what '" << options.inputs.front().path
                      << "' was verified from: " << read.error() << "\n";
            return fail_with(1);
        }
        files.insert(files.end(), read->begin(), read->end());
        std::expected<std::vector<artifact::SourceFile>, std::string> sources = detail::source_files(files);
        if (error || !sources) {
            std::cerr << "cppl: error: cannot record what '" << options.inputs.front().path
                      << "' was verified from: " << (sources ? error.message() : sources.error()) << "\n";
            return fail_with(1);
        }
        recorded.sources = std::move(*sources);
        auto definitions = detail::unit_definitions(options, 0, programs, scratch.path(), target);
        if (!definitions) {
            std::cerr << "cppl: error: cannot write verification interface '" << options.emit_interface
                      << "': " << definitions.error() << "\n";
            return fail_with(1);
        }
        recorded.definitions = std::move(*definitions);
        recorded.entries = std::move(exported);
        obligations::record_exported(recorded, std::move(laws));
        recorded.relies = std::move(relies);
        // Under a profile, what the compile claimed, for every reader to judge
        // by (SPEC.md MEM-053).
        if (summary.memory_safety.has_value()) {
            std::expected<artifact::MemorySafetyRecord, std::string> safety =
                detail::safety_record(*summary.memory_safety);
            if (!safety) {
                std::cerr << "cppl: error: cannot write verification interface '" << options.emit_interface
                          << "': " << safety.error() << "\n";
                return fail_with(1);
            }
            recorded.memory_safety = std::move(*safety);
        }
        detail::SymbolReader symbols(scratch.path());
        if (const auto bound = detail::bind_to_object(recorded, object, symbols); !bound) {
            std::cerr << "cppl: error: cannot write verification interface '" << options.emit_interface
                      << "': " << bound.error() << "\n";
            return fail_with(1);
        }
        if (const auto written = detail::write_interface(options.emit_interface, recorded); !written) {
            std::cerr << "cppl: error: cannot write verification interface '" << options.emit_interface
                      << "': " << written.error() << "\n";
            return fail_with(1);
        }
    }

    // Written last, once everything it describes exists, so a report is never
    // left describing a compile that did not complete (TRUST.md 36.2).
    if (!options.emit_trust_report.empty() && configuration.has_value()) {
        const std::expected<BuildRecord, std::string> build = detail::build_record(*configuration, options.clang);
        if (!build) {
            std::cerr << "cppl: error: cannot record the build in trust report '" << options.emit_trust_report
                      << "': " << build.error() << "\n";
            return fail_with(1);
        }
        if (const auto written = write_trust_report(options.emit_trust_report, render_trust_report(summary, *build));
            !written) {
            std::cerr << "cppl: error: cannot write trust report '" << options.emit_trust_report
                      << "': " << written.error() << "\n";
            return fail_with(1);
        }
    }
    return 0;
}

} // namespace cppl::driver
