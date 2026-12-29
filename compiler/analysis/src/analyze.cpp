#include "cppl/analysis/analyze.hpp"

#include "cppl/clang/ast.hpp"
#include "cppl/clang/bridge.hpp"
#include "cppl/decomposition/decomposition.hpp"
#include "cppl/diagnostics/diagnostic.hpp"
#include "cppl/elaboration/elaborate.hpp"
#include "cppl/frontend/projection.hpp"
#include "cppl/frontend/syntax.hpp"
#include "cppl/frontend/token.hpp"
#include "cppl/source/projection.hpp"
#include "cppl/vir/expr.hpp"
#include "cppl/vir/types.hpp"

#include <algorithm>
#include <cstddef>
#include <expected>
#include <iterator>
#include <string>
#include <utility>
#include <variant>
#include <vector>

namespace cppl::analysis {
namespace {
// A generated probe can copy the same parameter list several times,
// after prefixes of different lengths. Only a token copied from the
// scanned text has a written position. Keep Clang's presumed location
// on generated syntax and on diagnostics from other files.
void locate_copied_tokens(const frontend::TokenStream& stream, Result& result) {
    const auto& copies = result.projection.copies;
    for (auto& diagnostic : result.unit.diagnostics) {
        if (!diagnostic.main_file_offset)
            continue;
        const auto offset = *diagnostic.main_file_offset;
        const auto next = std::ranges::upper_bound(copies, offset, {}, &frontend::Projection::Copy::analysis);
        if (next == copies.begin())
            continue;
        const auto& copy = *std::prev(next);
        const auto within = offset - copy.analysis;
        if (within >= copy.original.length)
            continue;
        const auto original = copy.original.offset + within;
        const auto token = std::ranges::lower_bound(stream.tokens(), original, {},
                                                    [](const frontend::Token& t) { return t.span.offset; });
        if (token != stream.tokens().end() && token->span.offset == original &&
            token->span.end() <= copy.original.end())
            diagnostic.location = stream.location_of(*token);
    }
}

void select(clangbridge::ParseRequest& request, const frontend::Projection& projection,
            const frontend::Syntax& syntax) {
    request.validation_lookups.clear();
    request.selection.offsets.clear();
    request.selection.verified_offsets.clear();
    request.selection.law_offsets.clear();
    request.selection.pure_offsets.clear();
    request.selection.deduced_offsets.clear();
    request.selection.proposition_probes.clear();
    request.selection.refinements.clear();
    for (const auto& probe : projection.proposition_probes)
        request.selection.proposition_probes.push_back({probe.name, probe.shape, probe.owner});
    request.selection.invariant_forms.clear();
    for (const auto& invariant : projection.loop_invariants) {
        if (invariant.shape.kind != source::ProjectionKind::Expression)
            request.selection.invariant_forms.push_back({invariant.name, invariant.shape});
    }
    for (const auto& refinement : projection.refinement_probes) {
        if (refinement.shape.kind != source::ProjectionKind::Expression)
            request.selection.proposition_probes.push_back({refinement.probe, refinement.shape, {}});
        request.selection.refinements.push_back({refinement.name, refinement.probe, refinement.index_count,
                                                 refinement.alias_offset, refinement.predicate_offset});
    }
    for (const auto& use : projection.validation_lookups) {
        if (use.validation >= syntax.validations.size())
            continue;
        // `refinements` holds one entry per probe, in the order of the probes.
        if (const auto probe = projection.refinement_probe(syntax.validations[use.validation].refinement_index))
            request.selection.refinements[*probe].validation_calls.push_back(use.function_use);
    }
    request.selection.clause_owners.clear();
    request.selection.precondition_probes.clear();
    request.selection.prefix_probes.clear();
    request.selection.postcondition_probes.clear();
    auto& stated = request.selection.contract_probes;
    stated.clear();
    for (const frontend::ContractFunctions& contract : projection.contract_functions) {
        if (contract.function_index >= syntax.verified_functions.size())
            continue;
        const auto offset =
            projection.declaration_offset(syntax.verified_functions[contract.function_index].function_offset);
        if (!offset)
            continue;
        for (const std::string& precondition : contract.precondition_names) {
            request.selection.clause_owners.push_back({precondition, *offset});
            request.selection.precondition_probes.push_back({precondition, *offset});
        }
        for (const auto& membership : contract.dependent_parameters) {
            request.selection.clause_owners.push_back({membership.name, *offset});
            request.selection.prefix_probes.push_back(membership.name);
        }
        const auto state = [&](const std::string& probe) {
            if (!probe.empty())
                stated.push_back({probe, *offset});
        };
        state(contract.postcondition_name);
        std::ranges::for_each(contract.further_postcondition_names, state);
        if (!contract.postcondition_name.empty())
            request.selection.postcondition_probes.push_back(contract.postcondition_name);
        std::ranges::copy(contract.further_postcondition_names,
                          std::back_inserter(request.selection.postcondition_probes));
        std::ranges::for_each(contract.precondition_names, state);
        std::ranges::for_each(contract.measure_names, state);
        state(contract.dependent_result.name);
        std::ranges::for_each(contract.dependent_parameters, state, &frontend::MembershipProbe::name);
    }
    // What is no plain C++ condition is stated by a function of its own, and the
    // clause's is only declared.
    for (const auto& probe : projection.proposition_probes) {
        const auto clause = std::ranges::find(stated, probe.owner, &clangbridge::Selection::ClauseOwner::probe);
        if (clause != stated.end())
            clause->probe = probe.name;
    }
    for (const auto& declaration : projection.declaration_offsets)
        request.selection.offsets.push_back(declaration.analysis);
    for (const auto& marker : syntax.pure_markers) {
        if (const auto offset = projection.declaration_offset(marker.function_offset))
            request.selection.pure_offsets.push_back(*offset);
    }
    for (const auto& function : syntax.verified_functions) {
        if (const auto offset = projection.declaration_offset(function.function_offset)) {
            request.selection.verified_offsets.push_back(*offset);
            if (function.deduced_result.length != 0)
                request.selection.deduced_offsets.push_back(*offset);
        }
    }
    for (const auto& law : projection.specification_functions) {
        request.selection.offsets.push_back(law.analysis_offset);
        request.selection.law_offsets.push_back(law.analysis_offset);
    }
    request.selection.proof_only = projection.proof_only;
    request.selection.defined_clause_probes.clear();
    for (const frontend::ContractFunctions& contract : projection.contract_functions) {
        if (contract.function_index >= syntax.verified_functions.size() ||
            syntax.verified_functions[contract.function_index].body_open == 0)
            continue;
        auto& probes = request.selection.defined_clause_probes;
        probes.push_back(contract.postcondition_name);
        probes.insert(probes.end(), contract.further_postcondition_names.begin(),
                      contract.further_postcondition_names.end());
        probes.insert(probes.end(), contract.precondition_names.begin(), contract.precondition_names.end());
        probes.insert(probes.end(), contract.measure_names.begin(), contract.measure_names.end());
    }
}

// Validate the resolution of the original identifier and the unqualified
// name erasure emits. This runs only once, after all deduced types and
// decomposition bindings have settled. Never use a lookup AST as evidence.
std::expected<void, std::string> check_validations(const frontend::TokenStream& stream, const frontend::Syntax& syntax,
                                                   frontend::ProjectionOptions& options,
                                                   clangbridge::ParseRequest& request, Result& result) {
    if (syntax.validations.empty() || result.unit.has_errors ||
        std::ranges::any_of(result.projection.diagnostics,
                            [](const auto& issue) { return issue.severity == diagnostics::Severity::Error; }))
        return {};
    options.validation_lookup = true;
    auto lookup = frontend::project(stream, syntax, options);
    if (std::ranges::any_of(lookup.diagnostics,
                            [](const auto& issue) { return issue.severity == diagnostics::Severity::Error; }) ||
        lookup.validation_lookups.size() != syntax.validations.size() ||
        result.projection.validation_lookups.size() != syntax.validations.size())
        return std::unexpected("validation lookup did not cover every call (SPEC.md RUNTIMECHECK-018)");
    request.content = std::move(lookup.analysis);
    request.selection = {};
    request.validation_lookups.clear();
    request.recover_bindings = false;
    request.recover_contract_types = false;
    std::vector<bool> visited(syntax.validations.size());
    for (const auto& use : lookup.validation_lookups) {
        if (use.validation >= visited.size() || visited[use.validation])
            return std::unexpected("duplicate or unknown validation site (SPEC.md RUNTIMECHECK-018)");
        visited[use.validation] = true;
        const auto& site = syntax.validations[use.validation];
        const auto stated = lookup.refinement_probe(site.refinement_index);
        if (!stated)
            return std::unexpected("validation has no refinement declaration (SPEC.md RUNTIMECHECK-018)");
        const auto& probe = lookup.refinement_probes[*stated];
        request.validation_lookups.push_back(
            {use.type_use, probe.alias_offset, use.function_use, probe.predicate_offset, probe.name, site.location});
    }
    auto resolved = clangbridge::parse(request);
    if (!resolved)
        return std::unexpected(resolved.error());
    if (resolved->has_errors) {
        result.unit.has_errors = true;
        std::ranges::move(resolved->diagnostics, std::back_inserter(result.unit.diagnostics));
    }
    return {};
}

std::string spelling(const decomposition::ProofBinding& binding, const vir::Type& subject) {
    if (binding.kind == decomposition::BindingKind::Alias)
        return "__underlying_type(" + subject.representation.name + ")";
    if (!binding.type.representation.name.empty())
        return binding.type.representation.name;
    if (binding.type.is_boolean())
        return "bool";
    return {};
}

// The type Clang resolved for a split's subject: what a proof's subject probe
// returns, or what the body lowering read for a split on a runtime path.
const clangbridge::Type* subject_type(const clangbridge::TranslationUnit& unit, const std::string& subject) {
    if (const auto* probe = unit.find_by_name(subject))
        return &probe->result;
    for (const auto& function : unit.functions) {
        for (const auto& split : function.path_splits) {
            if (split.marker == subject)
                return &split.type;
        }
    }
    return nullptr;
}

// Gives `options` the type Clang deduced for each verified function that writes
// none (SPEC.md VERIFIED-009), and returns whether that changed what is
// projected. A function whose `result` still has no type is refused: its
// projection states no postcondition.
bool take_deduced_results(const frontend::Syntax& syntax, frontend::ProjectionOptions& options, Result& result) {
    bool changed = false;
    std::vector<clangbridge::Diagnostic> refusals;
    const auto refuse = [&](const frontend::VerifiedFunction& function, const std::string& reason) {
        refusals.push_back(
            {clangbridge::Severity::Error, clangbridge::Category::UnsupportedSemantics,
             "the return type of verified function '" + function.function_name + "' is deduced, and " + reason,
             function.function_location});
    };
    for (std::size_t index = 0; index < syntax.verified_functions.size(); ++index) {
        const frontend::VerifiedFunction& function = syntax.verified_functions[index];
        if (function.deduced_result.length == 0)
            continue;
        const auto offset = result.projection.declaration_offset(function.function_offset);
        const auto deduced =
            std::ranges::find_if(result.unit.deduced_results, [&](const clangbridge::DeducedResult& candidate) {
                return offset.has_value() && candidate.analysis_offset == *offset;
            });
        if (deduced == result.unit.deduced_results.end()) {
            // Where Clang rejected the unit, its own errors say why.
            if (!result.unit.has_errors)
                refuse(function, "no definition in this unit gives the contract's 'result' a type; define the function "
                                 "here, or write its return type (SPEC.md VERIFIED-009)");
        } else if (deduced->is_void) {
            changed = options.void_functions.insert(index).second || changed;
        } else if (!deduced->nameable) {
            refuse(function, "its type, '" + deduced->spelling +
                                 "', has no name the contract's 'result' can be declared with; return a type declared "
                                 "outside the function (SPEC.md VERIFIED-009)");
        } else if (std::string& known = options.deduced_results[index]; known != deduced->spelling) {
            known = deduced->spelling;
            changed = true;
        }
    }
    if (!changed && !refusals.empty()) {
        result.unit.has_errors = true;
        std::ranges::move(refusals, std::back_inserter(result.unit.diagnostics));
    }
    return changed;
}
} // namespace
std::expected<Result, std::string> analyze(const frontend::TokenStream& stream, const frontend::Syntax& syntax,
                                           frontend::ProjectionOptions options, clangbridge::ParseRequest request) {
    request.selection.specification_prefix = options.generated_prefix;
    for (unsigned pass = 0; pass <= 33; ++pass) {
        Result result;
        result.projection = frontend::project(stream, syntax, options);
        request.content = result.projection.analysis;
        request.recover_bindings = !result.projection.binding_probes.empty();
        request.recover_contract_types = !syntax.verified_functions.empty();
        select(request, result.projection, syntax);
        auto parsed = clangbridge::parse(request);
        if (!parsed)
            return std::unexpected(parsed.error());
        result.unit = std::move(*parsed);
        if (take_deduced_results(syntax, options, result))
            continue;
        bool changed = false;
        if (result.unit.has_errors) {
            for (std::size_t index = 0; index < syntax.verified_functions.size(); ++index) {
                const auto offset =
                    result.projection.declaration_offset(syntax.verified_functions[index].function_offset);
                const auto* function = offset ? result.unit.find_at_offset(*offset) : nullptr;
                if (function && function->result.kind == clangbridge::TypeKind::Void)
                    changed = options.void_functions.insert(index).second || changed;
            }
            if (changed)
                continue;
        }
        for (const auto& probe : result.projection.binding_probes) {
            const clangbridge::Type* written = subject_type(result.unit, probe.subject);
            if (!written)
                continue;
            auto type = elaboration::resolved_type(*written);
            if (!type)
                continue;
            vir::Expr value;
            value.type = *type;
            value.node = vir::ParameterRef{0, "subject"};
            auto description = decomposition::decompose({value, probe.location});
            const std::vector<decomposition::ProofBinding>* bindings = nullptr;
            if (const auto* sum = std::get_if<decomposition::SumDecomposition>(&description)) {
                if (probe.label == sum->residual.text)
                    bindings = &sum->residual_bindings;
                for (const auto& alternative : sum->cases)
                    if (alternative.label.text == probe.label)
                        bindings = &alternative.bindings;
            } else if (const auto* product = std::get_if<decomposition::ProductDecomposition>(&description)) {
                if (probe.product && probe.label == "components")
                    bindings = &product->fields;
            }
            if (!bindings || probe.index >= bindings->size())
                continue;
            const auto resolved = spelling((*bindings)[probe.index], *type);
            if (!resolved.empty() && options.binding_types[probe.key] != resolved) {
                options.binding_types[probe.key] = resolved;
                changed = true;
            }
        }
        if (!changed) {
            locate_copied_tokens(stream, result);
            // The recovery AST is never a verification input if Clang rejected
            // it. The normal diagnostic pipeline fails the unit closed.
            if (auto checked = check_validations(stream, syntax, options, request, result); !checked)
                return std::unexpected(checked.error());
            return result;
        }
    }
    return std::unexpected("proof binding type resolution exceeded the nesting limit");
}
} // namespace cppl::analysis
