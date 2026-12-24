// Projecting refinement types and validation expressions.

#include "cppl/diagnostics/diagnostic.hpp"
#include "cppl/frontend/projection.hpp"
#include "cppl/frontend/syntax.hpp"
#include "cppl/frontend/token.hpp"
#include "cppl/source/line_directive.hpp"
#include "cppl/source/location.hpp"
#include "cppl/source/projection.hpp"
#include "formal_projection.hpp"
#include "formula_tokens.hpp"
#include "projector.hpp"
#include "template_headers.hpp"

#include <algorithm>
#include <cstddef>
#include <optional>
#include <string>
#include <string_view>
#include <utility>
#include <vector>

namespace cppl::frontend {

using detail::projector::at_written_position;
using detail::projector::directives_within;
using detail::projector::Edit;
using detail::projector::Generated;
using detail::projector::generated_edit;
using detail::projector::lowering_moves_columns;
using detail::projector::Projector;
using detail::projector::resume_at;
using detail::projector::spelled_tokens;
using detail::projector::token_extent;

namespace {

using source::line_directive;

} // namespace

void Projector::project_refinements() {
    // A refinement type is runtime-bearing: the program keeps the alias it means
    // and loses only its predicate (SPEC.md REFINE-016, TRUST.md 8.1). The analysis
    // text gets the same alias, so every ordinary use of the name is Clang's, and
    // a probe stating the predicate with `self` and the indices bound.
    for (std::size_t index = 0; index < syntax.refinement_types.size(); ++index) {
        const RefinementType& refinement = syntax.refinement_types[index];
        const std::string lowering = canonical_lowering(stream, refinement);
        projection.runtime_lowerings.push_back(RuntimeLowering{refinement.range.span, lowering});
        // The alias is shorter than the declaration it lowers, but a validator
        // beside it can be longer than a declaration written on one line, and
        // would then move the code after it on that line (SPEC.md ERASE-018).
        if (lowering_moves_columns(stream, refinement.range.span, lowering)) {
            diagnostics::Diagnostic diagnostic;
            diagnostic.severity = diagnostics::Severity::Error;
            diagnostic.category = diagnostics::Category::UnsupportedSemantics;
            diagnostic.location = refinement.keyword_location;
            diagnostic.message = "refinement type '" + refinement.name +
                                 "' lowers to more C++ than its declaration takes on its line, so the code after it "
                                 "there would move";
            diagnostic.notes.push_back(
                diagnostics::Note{"end the line after the declaration's ';', or write the declaration across lines",
                                  refinement.keyword_location});
            projection.diagnostics.push_back(std::move(diagnostic));
        }

        // The predicate is stated once, over one carrier, for every index; a
        // base type that names an index has a carrier per index instead
        // (SPEC.md REFINE-016, DEP-007), which this implementation refuses by name.
        if (const auto named = detail::carrier_index(stream, refinement)) {
            const Token& token = stream.tokens()[*named];
            diagnostics::Diagnostic diagnostic;
            diagnostic.severity = diagnostics::Severity::Error;
            diagnostic.category = diagnostics::Category::UnsupportedSemantics;
            diagnostic.location = stream.location_of(token);
            diagnostic.message = "refinement type '" + refinement.name + "': its base type names the index '" +
                                 std::string(token.text) +
                                 "', and this implementation states a family's predicate over one carrier for "
                                 "every index (SPEC.md REFINE-016, DEP-007)";
            diagnostic.notes.push_back(diagnostics::Note{
                "write a base type that no index names, and state what depends on the index in the predicate",
                refinement.base_location});
            projection.diagnostics.push_back(std::move(diagnostic));
            continue;
        }

        const std::string suffix = std::to_string(index) + (options.unit_key.empty() ? "" : "_" + options.unit_key);
        RefinementProbe probe;
        probe.name = refinement.name;
        probe.probe = options.generated_prefix + "refinement_" + suffix;
        probe.refinement_index = index;
        probe.location = refinement.predicate_location;

        // The indices are parameters of the predicate, without their default
        // arguments: these belong to the alias, and `self` follows the indices.
        std::string parameters;
        for (const detail::templates::Parameter& written : detail::index_parameters(stream, refinement)) {
            parameters += spelled_tokens(stream, detail::span_of(stream.tokens(), written.begin, written.value)) + ", ";
            ++probe.index_count;
        }
        // `self` is an ordinary parameter of the base type, which is what makes
        // it a name Clang resolves rather than one CPPL invents (SPEC.md 17.1).
        parameters += spelled_tokens(stream, refinement.base) + " self";

        Generated replacement;
        replacement += "\n";
        replacement += line_directive(refinement.keyword_location.line, refinement.keyword_location.file);
        probe.alias_offset = replacement.size() + lowering.find("using ") + 6;
        // The alias restates the base type's tokens. Where that restatement is
        // the text as written, it is a copy of it, like any other.
        if (const source::ByteSpan written = token_extent(stream, refinement.base);
            written.length != 0 && spelled_tokens(stream, refinement.base) == stream.spelling(written)) {
            const std::size_t base = lowering.find(" = ", lowering.find("using ")) + 3;
            replacement.copies.push_back(Projection::Copy{replacement.size() + base, written});
        }
        replacement += lowering.substr(0, lowering.find(';') + 1); // the alias alone
        replacement += "\n";
        if (detail::symbolic_carrier(stream, refinement)) {
            // Analysis-only declaration, in the family's original scope. Its
            // name is reserved with the same prefix as the predicate probe.
            // Runtime erasure still emits exactly the original alias.
            replacement += "using " + probe.probe + "_carrier = " + spelled_tokens(stream, refinement.base) + ";\n";
        }
        replacement += line_directive(refinement.predicate_location.line, refinement.keyword_location.file);

        const auto formula = detail::project_formula(stream, refinement.predicate,
                                                     {false, &syntax, options.generated_prefix, options.unit_key});
        // A formal predicate -- a quantifier, a formal equality, an implication
        // or an equivalence -- is a proposition, not a C++ value, and projects
        // to a form Clang resolves but that is no `bool`. Its probe is read as
        // a proposition probe, as a law's is (GRAMMAR.md 14, 28; SPEC.md
        // REFINE-001), so it is declared `auto` like one.
        const bool formal = formula.shape.kind != source::ProjectionKind::Expression;
        replacement += formal ? "[[maybe_unused]] static auto " : "[[maybe_unused]] static bool ";
        probe.predicate_offset = replacement.size();
        // Keep the emitted validator's unqualified name and signature for
        // ordinary overload resolution, including argument-dependent lookup.
        const auto& callable =
            options.validation_lookup && !refinement.validator.empty() ? refinement.validator : probe.probe;
        replacement += callable;
        replacement += "(";
        replacement += parameters;
        replacement += ")";
        if (formula.failure) {
            diagnostics::Diagnostic diagnostic;
            diagnostic.severity = diagnostics::Severity::Error;
            diagnostic.category =
                formula.malformed ? diagnostics::Category::CpplSyntax : diagnostics::Category::UnsupportedSemantics;
            diagnostic.location = formula.failure_token && *formula.failure_token < stream.tokens().size()
                                      ? stream.location_of(stream.tokens()[*formula.failure_token])
                                      : refinement.predicate_location;
            diagnostic.message = "refinement type '" + refinement.name + "': " + *formula.failure;
            projection.diagnostics.push_back(std::move(diagnostic));
        }
        probe.shape = formula.shape;
        // A plain predicate is the author's own text, so it is copied where it
        // was written; a formal one is rewritten and has no such position. A
        // memory capability is a statement, as in a law's probe, so Clang
        // resolves its operands and elaboration finds it and refuses it by name.
        const bool capability = formula.shape.kind == source::ProjectionKind::Readable ||
                                formula.shape.kind == source::ProjectionKind::Writable ||
                                formula.shape.kind == source::ProjectionKind::Capabilities ||
                                formula.shape.kind == source::ProjectionKind::NullableCapability;
        if (formula.shape.kind == source::ProjectionKind::Expression) {
            replacement += " { return (";
            replacement += at_written_position(stream, refinement.predicate);
            replacement += "); }\n";
        } else if (capability) {
            replacement += " { " + formula.expression + "; }\n";
        } else {
            replacement += " { return (" + formula.expression + "); }\n";
        }
        replacement += directives_within(stream, refinement.range.span);
        replacement += resume_at(stream, refinement.range.span.end());

        // A validation runs the predicate as written, so it must be an ordinary
        // C++ expression (SPEC.md RUNTIMECHECK-020).
        if (!refinement.validator.empty() && !formula.failure &&
            formula.shape.kind != source::ProjectionKind::Expression) {
            diagnostics::Diagnostic diagnostic;
            diagnostic.severity = diagnostics::Severity::Error;
            diagnostic.category = diagnostics::Category::UnsupportedSemantics;
            diagnostic.location = refinement.predicate_location;
            diagnostic.message = "refinement type '" + refinement.name +
                                 "' states a formal predicate, which no validation can evaluate at run time";
            projection.diagnostics.push_back(std::move(diagnostic));
        }

        edits.push_back(generated_edit(refinement.range.span, std::move(replacement), std::nullopt,
                                       projection.refinement_probes.size()));
        projection.refinement_probes.push_back(std::move(probe));
    }
}

void Projector::project_validations() {
    // A validation expression calls the refinement's probe in the analysis
    // text, so Clang resolves its argument against the base type and the bridge
    // reads it as a test of that refinement; the runtime text calls the
    // validator the declaration lowers to (SPEC.md RUNTIMECHECK-018,
    // RUNTIMECHECK-021).
    //
    // A validation is runtime code, so one in proof-only syntax of a verified
    // body -- a ghost declaration, a claim that a path cannot occur, a case
    // split -- would never run, and its lowering would stand inside a span
    // erasure blanks. It is refused by name (SPEC.md RUNTIMECHECK-019).
    const auto within = [](const source::ByteSpan& inner, const source::ByteSpan& outer) {
        return inner.offset >= outer.offset && inner.end() <= outer.end();
    };
    for (std::size_t index = 0; index < syntax.validations.size(); ++index) {
        const ValidationExpression& validation = syntax.validations[index];
        const std::string suffix =
            std::to_string(validation.refinement_index) + (options.unit_key.empty() ? "" : "_" + options.unit_key);
        const std::string probe = options.generated_prefix + "refinement_" + suffix;
        if (options.validation_lookup) {
            // Preserve the original argument list and lexical environment.
            // sizeof forces type lookup without evaluating anything. The
            // built-in comma leaves the validator's bool value and category.
            const auto& refinement = syntax.refinement_types[validation.refinement_index];
            Edit use{validation.callee, "((void)sizeof("};
            const auto type_use = use.replacement.size();
            use.replacement += refinement.name + "*), ";
            use.validation_lookup = Projection::ValidationLookup{index, type_use, use.replacement.size()};
            use.replacement += refinement.validator + resume_at(stream, validation.callee.end());
            edits.push_back(std::move(use));
            edits.push_back(Edit{{validation.call_end, 0}, ")"});
        } else {
            Edit use{validation.callee, probe + resume_at(stream, validation.callee.end())};
            use.validation_lookup = Projection::ValidationLookup{index, 0, 0};
            edits.push_back(std::move(use));
        }
        const bool in_ghost = std::ranges::any_of(syntax.ghost_declarations, [&](const GhostDeclaration& ghost) {
            return within(validation.callee, ghost.erased);
        });
        const bool in_proof_syntax = std::ranges::any_of(syntax.path_contradictions,
                                                         [&](const PathContradiction& claim) {
                                                             return within(validation.callee, claim.span);
                                                         }) ||
                                     std::ranges::any_of(syntax.path_splits, [&](const PathCaseSplit& split) {
                                         return within(validation.callee, split.span);
                                     });
        if (in_ghost || in_proof_syntax) {
            diagnostics::Diagnostic diagnostic;
            diagnostic.severity = diagnostics::Severity::Error;
            diagnostic.category = diagnostics::Category::UnsupportedSemantics;
            diagnostic.location = validation.location;
            diagnostic.message = std::string("a validation expression is runtime code, and ") +
                                 (in_ghost ? "a ghost declaration never runs"
                                           : "a claim that a path cannot occur or a case split never runs");
            diagnostic.notes.push_back(diagnostics::Note{
                "validate the value in the verified body and name the result there (SPEC.md RUNTIMECHECK-019)",
                validation.location});
            projection.diagnostics.push_back(std::move(diagnostic));
            continue;
        }
        projection.runtime_lowerings.push_back(
            RuntimeLowering{validation.callee, lowered_validation(stream, syntax, validation)});
    }
}

} // namespace cppl::frontend
