#include "cppl/clang/ast.hpp"
#include "cppl/diagnostics/diagnostic.hpp"
#include "cppl/elaboration/elaborate.hpp"
#include "cppl/frontend/projection.hpp"
#include "cppl/frontend/syntax.hpp"
#include "cppl/frontend/words.hpp"
#include "cppl/source/location.hpp"
#include "cppl/vir/expr.hpp"
#include "cppl/vir/ids.hpp"
#include "cppl/vir/module.hpp"
#include "cppl/vir/types.hpp"
#include "elaborate_detail.hpp"

#include <algorithm>
#include <cstddef>
#include <cstdint>
#include <map>
#include <optional>
#include <string>
#include <utility>
#include <variant>
#include <vector>

namespace cppl::elaboration {

namespace detail::elaborator {

// WORD-006. Formal names can disappear before Clang parses the projection.
// Check those identifiers at the unit's own language level. Ordinary value
// names, types and proposition expressions still go through Clang.
bool valid_proof_names(const Request& request, diagnostics::Engine& engine) {
    bool valid = true;
    const auto check = [&](const std::string& name, const source::SourceLocation& location) {
        if (frontend::is_cpp_keyword(name, request.cplusplus)) {
            report(engine, diagnostics::Category::CpplSyntax, location,
                   "C++ keyword '" + name + "' cannot be a formal identifier (SPEC.md WORD-006)");
            valid = false;
        }
    };
    const auto visit = [&](const auto& self, const frontend::ProofStatement& step) -> void {
        if (step.kind == frontend::ProofStatementKind::Assume || step.kind == frontend::ProofStatementKind::Let) {
            check(step.reference, step.reference_location);
        }
        for (const auto& arm : step.arms) {
            for (const auto& binder : arm.binders)
                check(binder, arm.location);
            for (const auto& inner : arm.statements)
                self(self, inner);
        }
        for (const auto& inner : step.body)
            self(self, inner);
    };
    for (const auto& law : request.syntax.laws)
        check(law.name, law.name_location);
    for (const auto& proof : request.syntax.proofs) {
        if (!proof.inline_law)
            check(proof.name, proof.name_location);
        for (const auto& step : proof.statements)
            visit(visit, step);
    }
    for (const auto& split : request.syntax.path_splits)
        visit(visit, split.statement);
    return valid;
}

std::string described(const frontend::ProofDeclaration& declaration) {
    return (declaration.inline_law ? "law '" : "proof '") + declaration.name + "'";
}

// A refinement type declaration: the base type and the predicate, as Clang
// resolved them (SPEC.md 17).
//
// The probe binds the declaration's indices and then `self`, in that order, so
// the base type is the last parameter's type and the indices are the ones before
// it. Nothing about the predicate is read from the source here: what it means is
// the expression Clang resolved in the probe's body.
void elaborate_refinements(const Request& request, std::uint32_t& next_expression_id, Result& result,
                           diagnostics::Engine& engine) {
    for (std::size_t index = 0; index < request.syntax.refinement_types.size(); ++index) {
        const frontend::RefinementType& declaration = request.syntax.refinement_types[index];
        const auto probe =
            std::ranges::find_if(request.projection.refinement_probes, [index](const frontend::RefinementProbe& entry) {
                return entry.refinement_index == index;
            });
        if (probe == request.projection.refinement_probes.end()) {
            continue;
        }

        const std::string subject = "refinement type '" + declaration.name + "'";
        const clangbridge::Function* function = find_projected(request.unit, probe->probe, probe->location);
        if (function != nullptr && conjoins_capabilities(*function)) {
            report_conjoined_capabilities(engine, declaration.predicate_location, "the predicate of " + subject);
            continue;
        }
        // A capability on its own states storage permission, which holds of
        // storage for as long as the storage does and of no value: a refinement
        // restricts values (SPEC.md REFINE-001, REFINE-022).
        if (function != nullptr && !function->capabilities.empty()) {
            report(engine, diagnostics::Category::UnsupportedSemantics, declaration.predicate_location,
                   "the predicate of " + subject +
                       " states a memory capability, which is storage permission and not a property of a value",
                   "a refinement restricts the values of its base type (SPEC.md REFINE-001); 'readable' and "
                   "'writable' are read only on a verified function's capability channel (SPEC.md 12.10)");
            continue;
        }
        if (function == nullptr || !function->returned_value.has_value()) {
            report(engine, diagnostics::Category::Elaboration, declaration.predicate_location,
                   "the predicate of " + subject + " was not resolved",
                   function == nullptr ? "Clang did not resolve the projected predicate"
                                       : function->body_rejection.value_or("the predicate produced no value"));
            continue;
        }

        const std::optional<std::vector<vir::Parameter>> parameters = convert_parameters(*function, engine, subject);
        if (!parameters.has_value()) {
            continue;
        }
        if (parameters->empty()) {
            report(engine, diagnostics::Category::Elaboration, declaration.predicate_location,
                   "the predicate of " + subject + " states no value to refine");
            continue;
        }

        ExpressionElaborator elaborator(next_expression_id, request.cplusplus);
        std::optional<vir::Expr> predicate = elaborator.convert(*function->returned_value);
        if (!predicate.has_value()) {
            const auto& failure = elaborator.failure();
            report(engine, diagnostics::Category::UnsupportedSemantics,
                   failure.has_value() && failure->location.is_valid() ? failure->location
                                                                       : declaration.predicate_location,
                   subject + " has a predicate this implementation does not model: " +
                       (failure.has_value() ? failure->reason : "it has no representation"));
            continue;
        }
        if (!predicate->type.is_boolean() && !predicate->type.is_proposition()) {
            report(engine, diagnostics::Category::UnsupportedSemantics, declaration.predicate_location,
                   subject + " states a predicate of type '" + vir::describe(predicate->type) + "'",
                   "a refinement predicate states a proposition about 'self'");
            continue;
        }
        if (refuse_value_function(*predicate, declaration.predicate_location, "the predicate of " + subject, engine)) {
            continue;
        }
        predicate->provenance.range.begin = declaration.predicate_location;

        vir::RefinementDeclaration refined;
        refined.name = declaration.name;
        refined.identity = probe->probe;
        refined.base = parameters->back().type;
        refined.indices.assign(parameters->begin(), parameters->end() - 1);
        refined.predicate = std::move(*predicate);
        refined.range = declaration.range;
        refined.predicate_range.begin = declaration.predicate_location;
        result.module.refinements.push_back(std::move(refined));
    }
}

std::optional<std::vector<vir::Expr>> convert_dependent_parameters(
    const Request& request, const std::vector<frontend::MembershipProbe>& probes,
    const std::vector<vir::Parameter>& parameters, std::uint32_t& next_expression_id, diagnostics::Engine& engine,
    const std::vector<clangbridge::TemplateArgument>* arguments) {
    std::vector<vir::Expr> memberships;
    std::optional<std::uint32_t> previous;
    for (const auto& [name, location] : probes) {
        auto membership = convert_projected(request, name, location, next_expression_id,
                                            "dependent parameter membership", engine, arguments);
        if (!membership || refuse_value_function(*membership, location, "a dependent parameter's type", engine))
            return std::nullopt;
        auto* call = std::get_if<vir::Call>(&membership->node);
        auto* self =
            call && !call->arguments.empty() ? std::get_if<vir::ParameterRef>(&call->arguments.back().node) : nullptr;
        if (!call || !call->formal_membership || call->dependent_equality || !self ||
            self->parameter >= parameters.size() || (previous && self->parameter <= *previous) ||
            !membership->type.is_proposition() ||
            !(call->arguments.back().type.erased() == parameters[self->parameter].type.erased())) {
            report(engine, diagnostics::Category::UnsupportedSemantics, location,
                   "dependent parameter probe does not resolve to an ordered signature member");
            return std::nullopt;
        }
        previous = self->parameter;
        self->name = parameters[self->parameter].name; // the probe binds it under a generated name
        memberships.push_back(std::move(*membership));
    }
    return memberships;
}

// Resolves the written proofs of a unit against the laws they claim to prove.
//
// Nothing here decides whether a proof holds. It decides only what the author
// wrote: which law is named, at which arguments, and which proof a step uses.
void elaborate_proofs(const Request& request, const std::map<std::string, vir::LawId>& admitted_laws,
                      const std::map<std::string, std::string>& law_names, std::uint32_t& next_expression_id,
                      Result& result, diagnostics::Engine& engine) {
    // A proof is identified by its declaration position, so a step can name a
    // proof that is itself later found to be unsound: the reference resolves,
    // and the evidence still has to pass the kernel.
    std::map<std::string, std::size_t> declared;
    for (std::size_t index = 0; index < request.syntax.proofs.size(); ++index) {
        const frontend::ProofDeclaration& proof = request.syntax.proofs[index];
        if (!declared.emplace(frontend::proof_identity(request.syntax, proof), index).second) {
            report(engine, diagnostics::Category::CpplSyntax, proof.range.begin,
                   "proof '" + proof.name + "' is declared more than once",
                   "an earlier proof in this formal scope already has this name");
        }
    }
    const NamedLaws laws{result.module, admitted_laws};

    for (const frontend::ProofFunction& projected : request.projection.proof_functions) {
        const frontend::ProofDeclaration& declaration = request.syntax.proofs[projected.proof_index];

        const auto owner = declared.find(frontend::proof_identity(request.syntax, declaration));
        if (owner == declared.end() || owner->second != projected.proof_index) {
            continue; // a duplicate name, already reported
        }

        // The body of a Law proves that Law, which was read before it. Where
        // the Law was refused the reason was reported where the Law is declared,
        // and the body restates the same proposition, so it is left unread: one
        // refusal is reported once (SPEC.md LAW-002).
        const clangbridge::Function* claimed = nullptr;
        if (declaration.inline_law) {
            const auto projected_law =
                std::ranges::find_if(request.projection.specification_functions, [&](const auto& candidate) {
                    return candidate.law_index == *declaration.inline_law;
                });
            if (projected_law == request.projection.specification_functions.end()) {
                report(engine, diagnostics::Category::Elaboration, declaration.range.begin,
                       "the Law of this explicit proof body was not given formal meaning");
                continue;
            }
            claimed = request.unit.find_at_offset(projected_law->analysis_offset);
            if (claimed == nullptr || !admitted_laws.contains(claimed->usr)) {
                continue;
            }
        }

        const clangbridge::Function* function =
            proposition_function(request, projected.name, declaration.keyword_location);
        if (function != nullptr && !function->capabilities.empty()) {
            report(engine, diagnostics::Category::UnsupportedSemantics, declaration.proposition_location,
                   described(declaration) + " states a memory proposition, which no proof can establish",
                   "'readable' and 'writable' are not propositions the kernel checks; only a trusted law may admit "
                   "one, as an explicit assumption (SPEC.md TRUSTED-003, VERIFIED-044)");
            continue;
        }
        // A proposition states a fact, and evaluating it writes nothing
        // (SPEC.md DOMAIN-004): one that would is refused by the write.
        if (function != nullptr && function->written_effect.has_value()) {
            report(engine, diagnostics::Category::UnsupportedSemantics, declaration.range.begin,
                   "the proposition of " + described(declaration) +
                       " is not modeled by this implementation: " + *function->written_effect);
            continue;
        }
        if (function == nullptr || !function->returned_value.has_value()) {
            report(engine, diagnostics::Category::Elaboration, declaration.range.begin,
                   "the proposition of " + described(declaration) + " was not resolved",
                   function == nullptr ? "Clang did not resolve the projected proposition"
                                       : function->body_rejection.value_or("the proposition produced no value"));
            continue;
        }

        const std::optional<std::vector<vir::Parameter>> parameters =
            convert_parameters(*function, engine, described(declaration));
        if (!parameters.has_value() || refuse_refined_object(*function, declaration.proposition_location,
                                                             described(declaration), engine)) {
            continue;
        }

        ExpressionElaborator elaborator(next_expression_id, request.cplusplus);
        std::optional<vir::Expr> proposition = elaborator.convert(*function->returned_value);
        if (!proposition.has_value()) {
            const auto& failure = elaborator.failure();
            source::SourceLocation location = declaration.proposition_location;
            std::string reason = "its proposition is not modeled";
            if (failure.has_value()) {
                reason = failure->reason;
                if (failure->location.is_valid()) {
                    location = failure->location;
                }
            }
            report(engine, diagnostics::Category::UnsupportedSemantics, location,
                   described(declaration) + " cannot be given formal meaning: " + reason);
            continue;
        }
        if (refuse_value_function(*proposition, declaration.proposition_location, described(declaration),
                                  engine)) {
            continue;
        }

        std::optional<vir::LawId> law;
        if (claimed != nullptr) {
            vir::Call claim{vir::SymbolId{claimed->usr}, claimed->qualified_name, {}};
            for (std::size_t index = 0; index < parameters->size(); ++index) {
                vir::Expr argument;
                argument.id = vir::ExprId{next_expression_id++};
                argument.type = (*parameters)[index].type;
                argument.node = vir::ParameterRef{static_cast<std::uint32_t>(index), (*parameters)[index].name};
                claim.arguments.push_back(std::move(argument));
            }
            proposition->node = std::move(claim);
        }
        if (const auto* claim = std::get_if<vir::Call>(&proposition->node)) {
            const auto admitted = admitted_laws.find(claim->callee.usr);
            if (admitted != admitted_laws.end()) {
                law = admitted->second;
            } else if (const auto known = law_names.find(claim->callee.usr); known != law_names.end()) {
                report(engine, diagnostics::Category::Elaboration, declaration.proposition_location,
                       "law '" + known->second + "' was not given formal meaning, so proof '" + declaration.name +
                           "' has no goal to discharge",
                       "the law itself was reported above");
                continue;
            }
        }

        // The claim's arguments need no check here. `proves (L(...))` is an
        // ordinary C++ call, so Clang has already settled their number and
        // their types; which proposition they state is worked out where the
        // law's own proposition is known, by instantiating it at them.
        std::optional<std::vector<vir::ProofStep>> steps =
            convert_statements(request, declaration, projected, laws, *parameters, next_expression_id, engine,
                               &result.subject_states, &result.names);
        if (!steps.has_value()) {
            if (law)
                result.laws_with_refused_proofs.push_back(*law);
            continue;
        }
        auto dependent = convert_dependent_parameters(request, projected.dependent_parameters, *parameters,
                                                      next_expression_id, engine);
        if (!dependent) {
            if (law)
                result.laws_with_refused_proofs.push_back(*law);
            continue;
        }

        vir::Proof proof;
        proof.id = vir::ProofId{static_cast<std::uint32_t>(projected.proof_index)};
        proof.name = declaration.name;
        proof.law = law;
        proof.parameters = *parameters;
        proof.dependent_parameters = std::move(*dependent);
        proof.proposition = std::move(*proposition);
        proof.steps = std::move(*steps);
        proof.range = declaration.range;
        result.module.proofs.push_back(std::move(proof));
    }
}

} // namespace detail::elaborator

} // namespace cppl::elaboration
