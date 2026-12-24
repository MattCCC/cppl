#include "pipeline.hpp"

#include "call_variants.hpp"
#include "claims.hpp"
#include "cppl/analysis/analyze.hpp"
#include "cppl/artifact/evidence.hpp"
#include "cppl/artifact/interface.hpp"
#include "cppl/artifact/replay_inventory.hpp"
#include "cppl/automation/evidence.hpp"
#include "cppl/clang/ast.hpp"
#include "cppl/clang/bridge.hpp"
#include "cppl/diagnostics/diagnostic.hpp"
#include "cppl/diagnostics/projection.hpp"
#include "cppl/driver/buffer_compile.hpp"
#include "cppl/driver/options.hpp"
#include "cppl/driver/scratch.hpp"
#include "cppl/elaboration/elaborate.hpp"
#include "cppl/erasure/erase.hpp"
#include "cppl/frontend/projection.hpp"
#include "cppl/frontend/syntax.hpp"
#include "cppl/frontend/token.hpp"
#include "cppl/kernel/context.hpp"
#include "cppl/kernel/proof.hpp"
#include "cppl/kernel/proposition.hpp"
#include "cppl/obligations/contracts.hpp"
#include "cppl/obligations/generate.hpp"
#include "cppl/obligations/interface.hpp"
#include "cppl/obligations/law_exchange.hpp"
#include "cppl/obligations/obligation.hpp"
#include "cppl/obligations/proof_states.hpp"
#include "cppl/obligations/status.hpp"
#include "cppl/obligations/trust.hpp"
#include "cppl/source/digest.hpp"
#include "cppl/source/location.hpp"
#include "cppl/source/profile.hpp"
#include "cppl/source/representation.hpp"
#include "cppl/vir/capability.hpp"
#include "cppl/vir/expr.hpp"
#include "cppl/vir/module.hpp"
#include "cppl/vir/place.hpp"
#include "cppl/vir/types.hpp"
#include "evidence_io.hpp"
#include "explain.hpp"
#include "floating_target.hpp"
#include "interface_io.hpp"
#include "library_specification.hpp"
#include "math_mode.hpp"
#include "pipeline_diagnostics.hpp"
#include "profile_inputs.hpp"
#include "refinement_snapshot.hpp"
#include "target.hpp"

#include <algorithm>
#include <cstddef>
#include <cstdint>
#include <expected>
#include <filesystem>
#include <memory>
#include <optional>
#include <string>
#include <string_view>
#include <system_error>
#include <tuple>
#include <utility>
#include <vector>

namespace cppl::driver::detail {

namespace {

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

PipelineOutcome run_stages(const PipelineRequest& request, diagnostics::Engine& engine,
                           std::optional<std::string>& evidence, std::optional<std::string>& inventory,
                           std::optional<std::string>& refinement) {
    const bool capture_refinement = !request.emit.evidence.empty() && refinement_snapshot::requested();
    PipelineOutcome outcome;
    std::vector<obligations::Obligation> typed;
    // Objective-C's `@` words are its own in a unit of either Objective-C
    // language, and never C++L (RFC 0032 CLI-001).
    const bool objective_c = request.language == Language::ObjectiveCpp || request.objective_c_words;
    frontend::TokenStream stream =
        frontend::lex(request.preprocessed_text, request.original_path,
                      objective_c ? frontend::Dialect::ObjectiveCpp : frontend::Dialect::Cpp);
    stream.use_written_columns([&request](const std::string& file) -> std::optional<std::string> {
        if (request.original_text.has_value() && file == request.original_path) {
            return std::string(*request.original_text);
        }
        return written_text(file);
    });
    frontend::Syntax syntax = frontend::recognize(stream, engine);
    if (!objective_c && !engine.has_errors() && (!syntax.laws.empty() || frontend::writes_mathematics(stream))) {
        outcome.mathematical_text = math::lower_general(stream, syntax, engine, typed, request.imports);
        if (outcome.mathematical_text) {
            if (request.retain_written)
                request.retain_written(std::move(stream), std::move(syntax));
            stream = frontend::lex(outcome.mathematical_text->text, request.original_path);
            syntax = frontend::recognize(stream, engine);
        }
    }
    outcome.files = stream.files();

    if (engine.has_errors()) {
        // recognize() still returns whatever it built before the error, so a
        // caller such as the LSP's structural linter keeps a usable (if
        // partial) syntax tree instead of losing all C++L-aware tooling the
        // moment one construct is malformed (README.md, "Failure isolation").
        outcome.has_cppl = !syntax.empty();
        outcome.tokens = std::make_unique<frontend::TokenStream>(stream);
        outcome.syntax = std::make_unique<frontend::Syntax>(std::move(syntax));
        outcome.failed = true;
        return outcome;
    }

    if (!request.emit.evidence.empty() && replay_erasure_requested()) {
        outcome.erasure_source = capture_erasure_source(request, outcome, stream, syntax);
    }
    if (syntax.empty() && typed.empty() && !frontend::writes_domain_tokens(stream)) {
        // Ordinary C++: nothing to verify (ARCHITECTURE.md 81).
        outcome.tokens = std::make_unique<frontend::TokenStream>(stream);
        outcome.syntax = std::make_unique<frontend::Syntax>(std::move(syntax));
        if (request.check_ordinary_cpp_with_clang) {
            clangbridge::ParseRequest parse_request;
            parse_request.path = request.original_path;
            parse_request.arguments = request.clang_arguments;
            parse_request.profile = request.profile;
            parse_request.arguments.emplace_back("-w");
            // The original path may not exist on disk as this exact text
            // (a live editor buffer): parse the preprocessed text from a
            // scratch file instead, exactly as the C++L path below does for
            // its analysis projection, so #line-mapped locations still
            // point at request.original_path.
            const std::filesystem::path scratch_source = request.scratch / (request.stem + ".ordinary.cpp");
            if (!write_scratch_file(scratch_source, request.preprocessed_text)) {
                report(engine, diagnostics::Category::Internal,
                       "could not write a scratch copy of '" + request.original_path + "'");
                outcome.failed = true;
                return outcome;
            }
            parse_request.path = scratch_source.string();
            parse_request.arguments.emplace_back("-x");
            parse_request.arguments.emplace_back(preprocessed_type(request.language));

            const std::expected<clangbridge::TranslationUnit, std::string> unit = clangbridge::parse(parse_request);
            if (!unit.has_value()) {
                report(engine, diagnostics::Category::Internal, unit.error());
                outcome.failed = true;
                return outcome;
            }
            for (const clangbridge::Diagnostic& diagnostic : unit->diagnostics) {
                if (diagnostic.severity != clangbridge::Severity::Error &&
                    diagnostic.severity != clangbridge::Severity::Fatal) {
                    continue;
                }
                diagnostics::Diagnostic converted;
                converted.severity = convert(diagnostic.severity);
                converted.category = convert(diagnostic.category);
                converted.message = diagnostic.message;
                converted.location = diagnostic.location;
                // A location the bridge could not map back through #line
                // reports the scratch path; that is useless to a caller
                // matching diagnostics to the original document, so it is
                // replaced with the original path at an unknown line rather
                // than silently pointing at a file that will be deleted.
                if (converted.location.file == parse_request.path) {
                    converted.location.file = request.original_path;
                }
                engine.report(std::move(converted));
            }
            if (unit->has_errors) {
                outcome.failed = true;
            }
        }
        return outcome;
    }

    outcome.has_cppl = true;

    if (request.reject_if_cppl) {
        if (std::optional<PipelineRequest::Rejection> rejection = request.reject_if_cppl(syntax)) {
            report(engine, diagnostics::Category::UnsupportedSemantics, rejection->message, {}, rejection->note);
            outcome.tokens = std::make_unique<frontend::TokenStream>(stream);
            outcome.syntax = std::make_unique<frontend::Syntax>(std::move(syntax));
            outcome.failed = true;
            return outcome;
        }
    }

    for (const auto& function : syntax.verified_functions) {
        if (!function.memory_requests.empty() && !request.emit.evidence.empty()) {
            report(engine, diagnostics::Category::UnsupportedSemantics,
                   "standalone proof artifacts cannot preserve trusted memory requests",
                   function.memory_requests.front().access.location);
            outcome.failed = true;
            return outcome;
        }
    }
    frontend::ProjectionOptions projection_options;
    projection_options.profile = request.profile;
    projection_options.unit_key =
        source::hash_bytes(std::filesystem::absolute(request.original_path).string()).to_short_hex(12);

    // Every declaration the projector generates is named with this prefix, and
    // the body lowering reads a declaration so named as one it generated: a
    // loop clause, a claim's evidence, an unsafe or a ghost marker, never code
    // that runs. A name the author wrote with it would be read the same way, so
    // it is refused; C++ reserves such names for the implementation anyway.
    for (const frontend::Token& token : stream.tokens()) {
        if (token.kind == frontend::TokenKind::Identifier &&
            token.text.starts_with(projection_options.generated_prefix)) {
            report(engine, diagnostics::Category::CpplSyntax,
                   "'" + std::string(token.text) + "' begins with '" + projection_options.generated_prefix +
                       "', which names only what C++L generates",
                   stream.location_of(token), "rename it; a name containing '__' is reserved for the implementation");
        }
    }
    if (engine.has_errors()) {
        outcome.tokens = std::make_unique<frontend::TokenStream>(stream);
        outcome.syntax = std::make_unique<frontend::Syntax>(std::move(syntax));
        outcome.failed = true;
        return outcome;
    }

    // A first projection, only to report its own diagnostics and to get a
    // stable analysis path on disk before analysis::analyze iterates on the
    // projection to resolve proof binding types
    // (compiler/analysis/include/cppl/analysis/analyze.hpp). The projection
    // it eventually settles on, not this one, is what elaboration uses.
    const frontend::Projection initial_projection = frontend::project(stream, syntax, projection_options);
    for (const auto& diagnostic : initial_projection.diagnostics)
        engine.report(diagnostic);
    if (engine.has_errors()) {
        outcome.tokens = std::make_unique<frontend::TokenStream>(stream);
        outcome.syntax = std::make_unique<frontend::Syntax>(std::move(syntax));
        outcome.failed = true;
        return outcome;
    }

    // The driver's own program edits the arguments it compiles with by
    // CCC_OVERRIDE_OPTIONS before it reads them, and libclang never reads it,
    // so under it the analysis would be made under other options than the
    // program is compiled with (TRUST.md TCB-CLANG-006, SPEC.md ARITH-014).
    if (const std::optional<std::string> variable = argument_editing_environment()) {
        report(engine, diagnostics::Category::UnsupportedSemantics,
               "'" + request.original_path + "' is not verified: the environment variable " + *variable +
                   " is set, and the Clang driver edits the arguments it compiles the program with by it",
               {},
               "libclang, which makes the analysis a proof is about, does not read it; unset it, or write the "
               "options it adds on the command line");
        outcome.tokens = std::make_unique<frontend::TokenStream>(stream);
        outcome.syntax = std::make_unique<frontend::Syntax>(std::move(syntax));
        outcome.failed = true;
        return outcome;
    }

    // The analysis is made for the target the program is compiled for, which
    // the driver decides and may decide from more than the arguments say: the
    // prefix of its own name or a configuration file. Every width, layout and
    // conversion a proof rests on is that target's (TRUST.md TCB-CLANG-006,
    // SPEC.md ARITH-014).
    const std::expected<CompileTarget, std::string> target =
        compile_target(request.clang, request.clang_arguments, request.language);
    if (!target.has_value()) {
        report(engine, diagnostics::Category::UnsupportedSemantics,
               "'" + request.original_path + "' is not verified: " + target.error(), {},
               "a proof is made for the target the program is compiled for, and that target must be established");
        outcome.tokens = std::make_unique<frontend::TokenStream>(stream);
        outcome.syntax = std::make_unique<frontend::Syntax>(std::move(syntax));
        outcome.failed = true;
        return outcome;
    }

    if (const auto variant = declared_variant(request.clang, request.clang_arguments, request.language, stream)) {
        report(engine, diagnostics::Category::UnsupportedSemantics,
               "OpenMP may call another function than the one a call names, by '" + variant->written +
                   "', so no call of the unit is verified; remove the variant (SPEC.md DECLCOVER-021)",
               variant->location);
        outcome.tokens = std::make_unique<frontend::TokenStream>(stream);
        outcome.syntax = std::make_unique<frontend::Syntax>(std::move(syntax));
        outcome.failed = true;
        return outcome;
    }

    const std::filesystem::path analysis_path = request.scratch / (request.stem + ".analysis.cpp");
    if (!write_scratch_file(analysis_path, initial_projection.analysis)) {
        report(engine, diagnostics::Category::Internal,
               "could not write the projection of '" + request.original_path + "'");
        outcome.tokens = std::make_unique<frontend::TokenStream>(stream);
        outcome.syntax = std::make_unique<frontend::Syntax>(std::move(syntax));
        outcome.failed = true;
        return outcome;
    }

    clangbridge::ParseRequest parse_request;
    parse_request.path = analysis_path.string();
    parse_request.arguments = analysis_arguments(request.clang_arguments, *target);
    parse_request.wide_character = target->wide_character;
    parse_request.int_width = target->int_width;
    parse_request.floating = under_pragmas(target->floating, initial_projection.analysis);
    parse_request.profile = request.profile;
    // The unit's own language, whatever the scratch file is named, so the
    // analysis is made in the mode the program is compiled in (RFC 0032
    // CLI-002, CLI-008).
    parse_request.arguments.insert(parse_request.arguments.end(), {"-x", preprocessed_type(request.language), "-w"});
    parse_request.objective_c = request.language == Language::ObjectiveCpp;
    if (request.imports != nullptr) {
        parse_request.selection.recorded_functions = recorded_functions(*request.imports);
    }

    const std::expected<analysis::Result, std::string> analyzed =
        analysis::analyze(stream, syntax, projection_options, parse_request);
    outcome.tokens = std::make_unique<frontend::TokenStream>(stream);
    outcome.syntax = std::make_unique<frontend::Syntax>(syntax);
    if (!analyzed.has_value()) {
        report(engine, diagnostics::Category::Internal, analyzed.error());
        outcome.failed = true;
        return outcome;
    }
    // Named explicitly, the target is still only what the analysis was asked
    // for. What it was made for is what Clang reports, and nothing it resolved
    // is read unless that is the triple the program is compiled for.
    if (analyzed->unit.target != target->effective) {
        report(engine, diagnostics::Category::UnsupportedSemantics,
               "'" + request.original_path + "' is not verified: its C++ semantics were resolved for target '" +
                   analyzed->unit.target + "', and the Clang driver '" + request.clang +
                   "' compiles the program for '" + target->effective + "'",
               {},
               "a proof is made for the target the program is compiled for; a configuration the analysis cannot "
               "be given exactly is refused rather than verified for another machine");
        outcome.failed = true;
        return outcome;
    }
    outcome.target = target->effective;

    // analyze() may have iterated the projection to resolve proof binding
    // types; the resolved analysis text is what Clang actually parsed, so it
    // replaces what was written above before anything downstream reads the
    // scratch files (driver.cpp's prior behaviour, preserved exactly).
    const frontend::Projection& projection = analyzed->projection;
    if (!write_scratch_file(analysis_path, projection.analysis)) {
        report(engine, diagnostics::Category::Internal, "could not write resolved analysis projection");
        outcome.failed = true;
        return outcome;
    }

    const clangbridge::TranslationUnit& unit = analyzed->unit;
    for (const clangbridge::Diagnostic& diagnostic : unit.diagnostics) {
        if (diagnostic.severity != clangbridge::Severity::Error &&
            diagnostic.severity != clangbridge::Severity::Fatal) {
            continue;
        }
        diagnostics::Diagnostic converted;
        converted.severity = convert(diagnostic.severity);
        converted.category = convert(diagnostic.category);
        converted.message = diagnostic.message;
        converted.location = diagnostic.location;
        diagnostics::restore_projected_names(converted);
        engine.report(std::move(converted));
    }
    if (unit.has_errors) {
        outcome.failed = true;
        return outcome;
    }

    const elaboration::Result elaborated =
        elaboration::elaborate(elaboration::Request{syntax, projection, unit, target->language.standard}, engine);
    outcome.subject_states = elaborated.subject_states;
    outcome.names = elaborated.names;
    if (request.stop_after_elaboration) {
        return outcome;
    }

    static const obligations::Imports none;
    // The kernel checks the proposed induction cases and the whole proof.
    const obligations::CaseAutomation cases =
        [cache = request.search_cache](const kernel::Context& context,
                                       const kernel::Proposition& claim) -> std::optional<kernel::ProofTerm> {
        std::optional<automation::Evidence> found = automation::propose(context, claim, cache);
        if (!found.has_value())
            return std::nullopt;
        return std::move(found->proof);
    };
    std::vector<obligations::ProofTrace> traces;
    obligations::Program program = obligations::generate(elaborated.module, elaborated, engine,
                                                         request.imports != nullptr ? *request.imports : none, cases,
                                                         request.record_proof_states ? &traces : nullptr);
    for (auto& law : typed)
        program.obligations.push_back(std::move(law));
    if (!engine.has_errors()) {
        if (const auto refusal = bind_library_specification(request, program)) {
            report(engine, diagnostics::Category::UnsupportedSemantics,
                   "cannot bind the standard library specification for '" + request.original_path + "': " + *refusal);
            outcome.failed = true;
            return outcome;
        }
    }
    if (!engine.has_errors() && program.proofs.size() != syntax.proofs.size()) {
        report(engine, diagnostics::Category::Internal, "not every written proof produced explicit evidence");
    }
    // The proof returned by automation is needed for the compile gate, not
    // only for an optional --cppl-emit-evidence sidecar. A successful verdict
    // alone is not a certificate and cannot authorize erasure/code generation.
    std::vector<std::optional<kernel::ProofTerm>> accepted;
    const std::vector<obligations::ObligationResult> results =
        automation::verify(program, engine, nullptr, &accepted, request.search_cache);
    if (!engine.has_errors()) {
        // Only law export and the refinement snapshot need the original
        // vector after the compile gate. Transfer the trees in other builds.
        auto recorded = record_evidence(
            program, results, request.emit.laws || capture_refinement ? accepted : std::exchange(accepted, {}));
        if (!recorded) {
            report(engine, diagnostics::Category::Internal, "compile proof gate refused: " + recorded.error());
        } else if (auto replayed = recheck_recorded_evidence(*recorded); !replayed) {
            report(engine, diagnostics::Category::Internal, "compile proof gate refused: " + replayed.error());
        } else {
            // Reconstruct the expected ordered inventory from the generated
            // program, separately from the evidence recorder, on every compile.
            // Compare semantic fields using the existing canonical inventory
            // encoding. It contains marker proofs only, never full payloads.
            auto expected = record_replay_inventory(program, results);
            if (!expected) {
                report(engine, diagnostics::Category::Internal, "compile claim inventory refused: " + expected.error());
            } else if (artifact::replay_inventory(*recorded) != *expected) {
                report(engine, diagnostics::Category::Internal,
                       "compile claim inventory does not match the independently generated claims");
            } else {
                if (request.record_dependencies) {
                    if (auto graph = proof_graph(request.original_path, program, *recorded))
                        outcome.proof_graph = std::move(*graph);
                    else
                        report(engine, diagnostics::Category::Internal,
                               "cannot identify the checked proof dependencies");
                }
                if (!request.emit.evidence.empty()) {
                    inventory = std::move(*expected);
                    evidence = artifact::write_evidence(*recorded);
                }
            }
        }
    }

    // The verdicts in words, for editors. Taken from each verdict as the kernel
    // left it; nothing below reads them.
    outcome.verified = true;
    outcome.obligations.reserve(results.size());
    for (const obligations::ObligationResult& result : results) {
        ObligationRecord record;
        record.origin = result.obligation.origin;
        record.subject = result.obligation.subject;
        record.location = result.obligation.range.begin;
        record.status = result.verdict.status();
        if (!result.verdict.is_proven()) {
            record.reason = result.verdict.reason();
        }
        record.strategy = result.strategy;
        for (const obligations::TrustedPremise& premise : result.verdict.premises()) {
            record.premises.push_back(premise.name);
        }
        if (const obligations::WrittenProof* written = program.proof_for(result.obligation)) {
            record.written_proof = written->name;
        }
        if (result.obligation.origin == obligations::Origin::LawProposition && result.obligation.law.has_value()) {
            for (const vir::Proof& proof : elaborated.module.proofs) {
                if (proof.law == result.obligation.law) {
                    record.naming_proofs.push_back(proof.name);
                }
            }
        }
        for (const obligations::ProofTrace& trace : traces) {
            const bool names_law = result.obligation.origin == obligations::Origin::LawProposition &&
                                   trace.law.has_value() && trace.law == result.obligation.law;
            const bool is_own = result.obligation.origin == obligations::Origin::ProofProposition &&
                                result.obligation.proof == trace.proof;
            if (!names_law && !is_own) {
                continue;
            }
            record.proofs.push_back(trace);
            // Evidence submitted for this obligation is what its verdict says
            // it is, whatever was made of it before.
            if (trace.discharges) {
                record.proofs.back().accepted = result.verdict.is_proven() && record.written_proof == trace.name;
            }
        }
        record.goal = kernel::describe(result.obligation.goal);
        describe_goal(program, result, record);
        outcome.obligations.push_back(std::move(record));
    }
    // A trusted law admitting a memory proposition has no obligation, but an
    // editor shows it TRUSTED exactly as the trust report names it.
    std::size_t next_memory = 0;
    for (const obligations::TrustedMemoryAssumption& assumption : program.memory_assumptions) {
        ObligationRecord record;
        record.origin = obligations::Origin::LawProposition;
        record.subject = assumption.name;
        record.location = assumption.location;
        record.status = obligations::Status::Trusted;
        record.strategy = "explicit trusted assumption";
        record.goal = assumption.statement;
        record.memory_assumption_id = assumption.identity.text();
        // Generation retains source order, omitting malformed declarations.
        // Match only the corresponding resolved declaration, never parse
        // a rendered capability back into a permission or a type.
        const auto& declarations = elaborated.module.memory_assumptions;
        while (next_memory < declarations.size() && (declarations[next_memory].name != assumption.name ||
                                                     declarations[next_memory].range.begin != assumption.location))
            ++next_memory;
        if (next_memory == declarations.size()) {
            report(engine, diagnostics::Category::Internal, "trusted memory declaration is missing from its unit");
            outcome.failed = true;
            return outcome;
        }
        const auto& declaration = declarations[next_memory++];
        for (const auto& parameter : declaration.parameters) {
            record.variables.push_back({parameter.name, vir::describe(parameter.type)});
            record.binders.push_back(parameter.name + ": " + record.variables.back().type);
        }
        for (const auto& membership : declaration.dependent_parameters)
            record.hypotheses.push_back(vir::describe(membership));
        if (declaration.premise)
            record.hypotheses.push_back(vir::describe(*declaration.premise));
        for (const auto& access : declaration.capabilities) {
            if (access.place.root.id >= declaration.parameters.size() || access.extent.size() > 1) {
                report(engine, diagnostics::Category::Internal, "invalid trusted memory capability in report");
                outcome.failed = true;
                return outcome;
            }
            const auto& parameter = declaration.parameters[access.place.root.id];
            const auto extent = access.extent.empty() ? std::string{} : vir::describe(access.extent.front());
            record.memory_accesses.push_back({vir::describe(access.kind), parameter.name, extent, access.location});
            if (!record.conclusion.empty())
                record.conclusion += " && ";
            record.conclusion += vir::describe(access);
        }
        record.explanation.emplace_back("No proof statement consumes this memory assumption (SPEC.md TRUSTED-003).");
        outcome.obligations.push_back(std::move(record));
    }

    outcome.counters.laws += elaborated.module.laws.size() + typed.size();
    std::size_t declaration_obligations = 0;
    for (const obligations::ObligationResult& result : results) {
        if (result.obligation.origin == obligations::Origin::LawProposition ||
            result.obligation.origin == obligations::Origin::FunctionContract) {
            ++declaration_obligations;
        }
        if (result.verdict.is_proven()) {
            if (result.obligation.origin == obligations::Origin::FunctionContract) {
                ++outcome.counters.contracts_proven;
            } else if (result.obligation.origin == obligations::Origin::CallPrecondition) {
                ++outcome.counters.call_preconditions_proven;
            } else if (result.obligation.origin == obligations::Origin::LawProposition) {
                ++outcome.counters.proven;
            } else if (result.obligation.origin == obligations::Origin::ProofProposition) {
                ++outcome.counters.proofs_proven;
            } else if (result.obligation.origin == obligations::Origin::LoopEntry ||
                       result.obligation.origin == obligations::Origin::LoopPreservation) {
                ++outcome.counters.loop_invariants_proven;
            } else if (result.obligation.origin == obligations::Origin::LoopDescent) {
                ++outcome.counters.loop_measures_proven;
            } else if (result.obligation.origin == obligations::Origin::CallDescent) {
                ++outcome.counters.call_measures_proven;
            } else if (result.obligation.origin == obligations::Origin::OmittedCase) {
                ++outcome.counters.omitted_cases_proven;
            } else if (result.obligation.origin == obligations::Origin::ImpossiblePath) {
                ++outcome.counters.impossible_paths_proven;
            } else if (result.obligation.origin == obligations::Origin::DefinedBehavior) {
                ++outcome.counters.defined_operations_proven;
            }
            if (result.obligation.law && program.proof_for(result.obligation) != nullptr) {
                ++outcome.counters.proven_by_written_proof;
            }
        } else if (result.verdict.is_trusted()) {
            // An explicit assumption is neither proven nor unresolved: it is a
            // recorded gap (SPEC.md 27.1). Counting it as unresolved would fail
            // the build; counting it as proven would hide it. The trust closure
            // below names it.
            ++outcome.counters.trusted;
        } else {
            ++outcome.counters.unresolved;
        }
    }
    // A contract built from conditions has no single obligation of its own: it
    // is established when every one of its conditions is proven, and those of
    // its recursion group. It states total correctness only where its
    // termination is established too (SPEC.md CORRECT-006).
    const auto conditions_proven = [&](const obligations::ContractVerification& contract) {
        return !contract.conditions.empty() &&
               std::ranges::all_of(contract.conditions, [&results](
                                                            const obligations::VerificationCondition& condition) {
                   return condition.obligation < results.size() && results[condition.obligation].verdict.is_proven();
               });
    };
    for (const obligations::ContractVerification& contract : program.contracts) {
        if (!contract.partial) {
            continue;
        }
        ++declaration_obligations;
        // Another unit's contract was established by its interface, not proven
        // here, so it accounts for its declaration and is counted apart
        // (SPEC.md TUBOUND-006).
        if (contract.imported.has_value()) {
            ++outcome.counters.contracts_imported;
            continue;
        }
        // An abstract function's contract is a statement its overrides are
        // checked against, not a claim (SPEC.md CLASS-016).
        if (contract.abstract) {
            continue;
        }
        if (conditions_proven(contract) && std::ranges::all_of(contract.recursion, [&](std::size_t member) {
                return member < program.contracts.size() && conditions_proven(program.contracts[member]);
            })) {
            ++outcome.counters.contracts_proven;
            if (!contract.total) {
                ++outcome.counters.partial_contracts_proven;
            }
        }
    }
    // Every claim counted as proven above has a trust closure, and none is
    // counted without one. A report that could not attribute a dependency, or
    // that lost a claim on the way, would show fewer assumptions than the build
    // rests on, so either is an internal error rather than a shorter report
    // (TRUST.md 2.10, TCB-REPORT-002, TCB-REPORT-006).
    outcome.counters.closure = obligations::close_trust(program, results);
    outcome.claims = claims_of(program, elaborated.module, results, outcome.counters.closure);
    // A trusted law admitting a memory proposition is recorded after the
    // obligations, and is an assumption like any other trusted law.
    for (std::size_t index = results.size(); index < outcome.obligations.size(); ++index) {
        const ObligationRecord& record = outcome.obligations[index];
        ClaimRecord claim;
        claim.kind = obligations::ClaimKind::Law;
        claim.subject = record.subject;
        claim.location = record.location;
        claim.status = record.status;
        claim.obligations.push_back(index);
        outcome.claims.push_back(std::move(claim));
    }
    const auto claims = [&outcome](obligations::ClaimKind kind) {
        return static_cast<std::size_t>(
            std::ranges::count(outcome.counters.closure.claims, kind, &obligations::ClaimClosure::kind));
    };
    // What each claim rests on, for an editor to name beside its verdict as the
    // trust report names it, including what reaches it only through a proof it
    // uses, a verified function it calls or another unit's contract (TRUST.md
    // TCB-REPORT-002, TCB-REPORT-004, TCB-REPORT-005). A claim's location is its
    // anchoring obligation's, which may be one of its paths.
    const auto add = [](std::vector<std::string>& to, std::string value) {
        if (std::ranges::find(to, value) == to.end()) {
            to.push_back(std::move(value));
        }
    };
    const auto at = [](const std::string& file, std::uint32_t line) {
        return file + ":" + std::to_string(line);
    };
    const auto model = [](std::string name) {
        constexpr std::string_view suffix = " model";
        if (name.ends_with(suffix)) {
            name.resize(name.size() - suffix.size());
        }
        return name;
    };
    for (const obligations::ClaimClosure& claim : outcome.counters.closure.claims) {
        for (ObligationRecord& record : outcome.obligations) {
            if (!(record.location == claim.location)) {
                continue;
            }
            record.floating_environment |= obligations::rests_on_floating_environment(claim);
            for (const auto& use : claim.memory_uses)
                add(record.premises, use.name);
            for (const obligations::TrustedPremise& premise : claim.premises) {
                add(record.premises, premise.name);
            }
            for (const obligations::LibraryDependency& library : claim.library) {
                add(record.models, std::string(source::describe_model(library.model)));
            }
            for (const obligations::UnsafeDependency& block : claim.unsafe) {
                add(record.unsafe, at(block.location.file, block.location.line));
            }
            for (const obligations::RuntimeCheck& site : claim.runtime) {
                add(record.validations, site.refinement + " at " + at(site.location.file, site.location.line));
            }
            for (const obligations::ImportedDependency& imported : claim.imported) {
                record.imported.push_back(ImportedRecord{imported.name, imported.origin});
                for (const artifact::Premise& premise : imported.premises) {
                    add(record.premises, premise.name);
                }
                for (const artifact::Model& recorded : imported.models) {
                    add(record.models, model(recorded.name));
                }
                for (const artifact::UnsafeBlock& block : imported.unsafe) {
                    add(record.unsafe, at(block.file, block.line));
                }
                for (const artifact::RuntimeCheck& site : imported.runtime) {
                    add(record.validations, site.refinement + " at " + at(site.file, site.line));
                }
            }
        }
    }
    if (outcome.counters.closure.assumptions.size() != outcome.counters.trusted) {
        outcome.counters.closure.faults.emplace_back("a trusted law is not reported as TRUSTED");
    }
    if (claims(obligations::ClaimKind::Law) != outcome.counters.proven ||
        claims(obligations::ClaimKind::Proof) != outcome.counters.proofs_proven ||
        claims(obligations::ClaimKind::Contract) != outcome.counters.contracts_proven ||
        claims(obligations::ClaimKind::OmittedCase) != outcome.counters.omitted_cases_proven ||
        claims(obligations::ClaimKind::ImpossiblePath) != outcome.counters.impossible_paths_proven) {
        outcome.counters.closure.faults.emplace_back("a proven claim has no trust closure");
    }
    for (const frontend::UnsafeBlock& block : syntax.unsafe_blocks) {
        if (block.nested) {
            continue; // part of the region that holds it
        }
        outcome.counters.unsafe_boundaries.push_back(PipelineOutcome::Counters::UnsafeBoundary{
            block.location,
            block.function_index.has_value() && *block.function_index < syntax.verified_functions.size()
                ? syntax.verified_functions[*block.function_index].function_name
                : std::string{},
            {}});
    }
    for (const std::size_t index : elaborated.unsafe_functions) {
        const frontend::UnsafeFunction& function = syntax.unsafe_functions[index];
        outcome.counters.unsafe_boundaries.push_back(
            PipelineOutcome::Counters::UnsafeBoundary{function.function_location, {}, function.function_name});
    }
    std::ranges::stable_sort(
        outcome.counters.unsafe_boundaries, {}, [](const PipelineOutcome::Counters::UnsafeBoundary& boundary) {
            return std::tie(boundary.location.file, boundary.location.line, boundary.location.column);
        });
    // A contract that rests on an unsafe block this report cannot name would
    // be reported resting on less than it does (TRUST.md TCB-REPORT-005).
    for (const obligations::ClaimClosure& claim : outcome.counters.closure.claims) {
        for (const obligations::UnsafeDependency& dependency : claim.unsafe) {
            const bool named =
                std::ranges::any_of(outcome.counters.unsafe_boundaries,
                                    [&dependency](const PipelineOutcome::Counters::UnsafeBoundary& known) {
                                        return known.function.empty() && known.location == dependency.location;
                                    });
            if (!named) {
                outcome.counters.closure.faults.push_back("the contract of '" + claim.subject +
                                                          "' rests on an unsafe block this unit does not declare");
            }
        }
    }
    for (const std::string& fault : outcome.counters.closure.faults) {
        report(engine, diagnostics::Category::Internal, "what a claim rests on cannot be reported: " + fault);
    }
    settle_partial_contracts(request, program, elaborated.module, unit, outcome, engine);
    // What an interface of this unit would record. The driver writes it only
    // once the whole unit, and its object, were produced without error.
    outcome.exported = obligations::exported_contracts(program, outcome.counters.closure);
    // Each record names the symbol Clang gives its function, which the
    // driver binds to the object it writes (SPEC.md BIND-001). One Clang does
    // not name is left empty, and refused there. A function of vague linkage
    // has no one definition a link is sure to use, so no record of it is
    // written: each unit that defines it verifies its own.
    std::erase_if(outcome.exported, [&unit](const artifact::Entry& entry) {
        const clangbridge::Function* function = unit.find_by_usr(entry.symbol);
        return function != nullptr && function->vague_linkage;
    });
    for (artifact::Entry& entry : outcome.exported) {
        if (const clangbridge::Function* function = unit.find_by_usr(entry.symbol)) {
            entry.linkage = function->linkage_name;
        }
    }

    if (request.emit.laws) {
        outcome.laws = obligations::exported_laws(program, results, accepted, request.original_path);
    }

    // A trusted law admitting a memory proposition is accounted for by its
    // recorded assumption rather than by an obligation (SPEC.md TRUSTED-003).
    declaration_obligations += program.memory_assumptions.size();
    // A verified declaration restating a function's contract is accounted for
    // by that function's one contract (SPEC.md TU-003).
    declaration_obligations += elaborated.redeclarations;
    // One of a class template's members this unit uses nowhere has no
    // specialization to prove, and is named in a warning.
    declaration_obligations += elaborated.uninstantiated_members;
    const std::size_t required = syntax.laws.size() + syntax.verified_functions.size() + typed.size();
    if (declaration_obligations < required) {
        outcome.counters.unresolved += required - declaration_obligations;
        if (!engine.has_errors()) {
            report(engine, diagnostics::Category::Internal,
                   "not every formal declaration produced a verification obligation");
        }
    }

    const erasure::Erased erased = erasure::erase(stream, syntax, projection, engine);
    if (!erased.report.preserved()) {
        outcome.failed = true;
        return outcome;
    }

    if (engine.has_errors()) {
        outcome.failed = true;
        return outcome;
    }

    // What Clang compiles is the text erasure has just checked, written only
    // now, so no earlier projection of the unit can stand in for it
    // (TCB-ERASE-006).
    //
    // The runtime program is preprocessed C++, and `.ii` says so to Clang as
    // well as `-x` does. Clang then names the compile unit in debug information
    // after the source its first line marker names, the user's own file, rather
    // than after this scratch file, which is gone once the build ends and whose
    // random directory would differ in every object built (ARCH-ERASE-003).
    //
    // It is named after the source's own stem, in a directory of its own, so an
    // output Clang names after its input when no `-o` names one, such as the
    // object of `-c`, is named as the source's would be: `main.o`, not
    // `main.cpp.runtime.o`.
    const std::filesystem::path runtime_path =
        request.scratch / (std::filesystem::path(request.stem).stem().string() + ".ii");
    if (!write_scratch_file(runtime_path, erased.runtime)) {
        report(engine, diagnostics::Category::Internal, "could not write the runtime program");
        outcome.failed = true;
        return outcome;
    }

    // Independently parse the erased bytes before publishing an external
    // verified interface. The analysis projection has proof-only declarations;
    // its ABI facts must agree with the actual runtime translation unit.
    std::vector<refinement_snapshot::AbiPair> refinement_abi;
    if (!outcome.exported.empty()) {
        auto abi_request = parse_request;
        abi_request.path = runtime_path.string();
        abi_request.content.reset();
        abi_request.selection = {};
        abi_request.profile = source::MemoryProfile::Ordinary;
        abi_request.recover_bindings = false;
        abi_request.recover_contract_types = false;
        for (const auto& entry : outcome.exported)
            abi_request.abi_symbols.push_back({entry.symbol, entry.linkage});
        const auto observed = clangbridge::parse(abi_request);
        const auto expected_digest = source::hash_bytes(erased.runtime).to_hex();
        if (!observed || observed->has_errors || observed->target != unit.target ||
            observed->abi_runtime_digest != expected_digest) {
            report(engine, diagnostics::Category::Internal,
                   "erased runtime ABI scan did not resolve the checked runtime bytes and target");
            outcome.failed = true;
            return outcome;
        }
        for (const auto& entry : outcome.exported) {
            const auto* expected = unit.find_by_usr(entry.symbol);
            const auto* actual = observed->find_by_usr(entry.symbol);
            const auto count = std::ranges::count(observed->functions, entry.symbol, &clangbridge::Function::usr);
            if (!expected || !actual || count != 1 || !expected->abi_snapshot || !actual->abi_snapshot ||
                expected->linkage_name != actual->linkage_name || *expected->abi_snapshot != *actual->abi_snapshot) {
                report(engine, diagnostics::Category::UnsupportedSemantics,
                       "the erased runtime ABI of '" + entry.symbol + "' does not match the verified definition" +
                           abi_difference(expected, actual));
                outcome.failed = true;
                return outcome;
            }
            if (capture_refinement) {
                refinement_abi.push_back({entry.symbol, expected->linkage_name, actual->linkage_name,
                                          *expected->abi_snapshot, *actual->abi_snapshot});
            }
        }
    }

    if (!request.emit.projection.empty() && !write_scratch_file(request.emit.projection, erased.runtime)) {
        report(engine, diagnostics::Category::Internal,
               "could not write the runtime projection to '" + request.emit.projection + "'");
        outcome.failed = true;
        return outcome;
    }

    if (capture_refinement) {
        if (!inventory || !evidence) {
            report(engine, diagnostics::Category::Internal,
                   "refinement capture requires a complete evidence inventory");
            outcome.failed = true;
            return outcome;
        }
        auto captured = refinement_snapshot::capture(
            request.original_path, unit.target, request.clang_arguments, stream.text(), projection.analysis,
            erased.runtime, elaborated.module, program, results, accepted, outcome.counters.closure, outcome.exported,
            refinement_abi, erased.report, clangbridge::clang_version(), parse_request.arguments,
            static_cast<std::uint32_t>(request.language), static_cast<std::uint32_t>(request.profile),
            refinement_snapshot::erasure_plan(stream, syntax), unit, syntax, projection);
        if (!captured) {
            report(engine, diagnostics::Category::UnsupportedSemantics, captured.error());
            outcome.failed = true;
            return outcome;
        }
        refinement = std::move(*captured);
    }
    outcome.runtime_path = runtime_path.string();
    outcome.runtime_digest = source::hash_bytes(erased.runtime).to_hex();
    outcome.profile_inputs = profile_inputs_of(program, results, outcome.counters.closure, elaborated.module, unit);
    if (capture_refinement && replay_erasure_requested() &&
        !capture_erased_ast(std::move(parse_request), projection, syntax, outcome)) {
        report(engine, diagnostics::Category::Internal, "could not capture the erased program for semantic replay");
        outcome.failed = true;
    }
    return outcome;
}

} // namespace

PipelineOutcome run_pipeline(const PipelineRequest& request, diagnostics::Engine& engine) {
    if (request.emit.evidence.empty()) {
        std::optional<std::string> unused, unused_inventory, unused_refinement;
        return run_stages(request, engine, unused, unused_inventory, unused_refinement);
    }
    const std::string refinement_path = request.emit.evidence + ".refinement.wire";
    if (refinement_snapshot::requested()) {
        std::error_code error;
        std::filesystem::remove(refinement_path, error);
        if (error) {
            report(engine, diagnostics::Category::Internal, "could not withdraw an earlier refinement capture");
            PipelineOutcome failed;
            failed.failed = true;
            return failed;
        }
    }
    std::optional<std::string> evidence, inventory, refinement;
    PipelineOutcome outcome = run_stages(request, engine, evidence, inventory, refinement);
    if (outcome.failed)
        return outcome;
    // A unit with C++L in it that verified has its evidence recorded; one
    // without has nothing to verify and an empty document says so.
    if (outcome.has_cppl && !evidence.has_value()) {
        report(engine, diagnostics::Category::Internal, "the unit verified and its proof evidence was not recorded");
        outcome.failed = true;
        return outcome;
    }
    const std::string text = evidence.value_or(artifact::write_evidence(no_evidence()));
    const auto decoded = artifact::read_evidence(text);
    if (!decoded) {
        report(engine, diagnostics::Category::Internal, "the proof evidence is not representable: " + decoded.error());
        outcome.failed = true;
        return outcome;
    }
    if (auto replayed = recheck_recorded_evidence(*decoded); !replayed) {
        report(engine, diagnostics::Category::Internal,
               "the serialized proof evidence is refused: " + replayed.error());
        outcome.failed = true;
        return outcome;
    }
    const auto expected = inventory.value_or(empty_replay_inventory());
    if ((outcome.has_cppl && !inventory.has_value()) || artifact::replay_inventory(*decoded) != expected) {
        report(engine, diagnostics::Category::Internal,
               "serialized evidence differs from the independent claim inventory");
        outcome.failed = true;
        return outcome;
    }
    if (replay_inventory_requested()) {
        if (!write_scratch_file(request.emit.evidence + ".inventory", expected)) {
            report(engine, diagnostics::Category::Internal, "could not write the independent claim inventory");
            outcome.failed = true;
            return outcome;
        }
    }
    if (replay_erasure_requested() && !record_erasure(request, outcome)) {
        withdraw_evidence(request.emit.evidence);
        report(engine, diagnostics::Category::Internal, "could not record the runtime projection for replay");
        outcome.failed = true;
        return outcome;
    }
    if (!write_scratch_file(request.emit.evidence, text)) {
        withdraw_evidence(request.emit.evidence);
        report(engine, diagnostics::Category::Internal,
               "could not write the proof evidence to '" + request.emit.evidence + "'");
        outcome.failed = true;
    }
    if (!outcome.failed && refinement && !write_scratch_file(refinement_path, *refinement)) {
        withdraw_evidence(request.emit.evidence);
        std::error_code error;
        std::filesystem::remove(refinement_path, error);
        report(engine, diagnostics::Category::Internal, "could not publish the refinement capture");
        outcome.failed = true;
    }
    return outcome;
}

PipelineRequest::Rejection unsupported_language(const Input& input) {
    const std::string compiled =
        input.type.empty() ? "is named as a file C++L does not read, which Clang compiles in the language its "
                             "name selects"
                           : "is compiled as '" + input.type + "', selected by '" + input.selected_by +
                                 "', a language C++L does not verify";
    return PipelineRequest::Rejection{
        "'" + input.path + "' contains C++L constructs and " + compiled,
        "C++L verifies C++ and Objective-C++ units; select one of them for it, or remove its C++L constructs"};
}

} // namespace cppl::driver::detail
