#include "cppl/obligations/generate.hpp"

#include "contracts_conditions.hpp"
#include "coverage.hpp"
#include "cppl/diagnostics/diagnostic.hpp"
#include "cppl/kernel/check.hpp"
#include "cppl/kernel/context.hpp"
#include "cppl/kernel/proposition.hpp"
#include "cppl/kernel/term.hpp"
#include "cppl/kernel/types.hpp"
#include "cppl/obligations/interface.hpp"
#include "cppl/obligations/obligation.hpp"
#include "cppl/obligations/proof_states.hpp"
#include "cppl/source/digest.hpp"
#include "cppl/source/location.hpp"
#include "cppl/source/refinement_index.hpp"
#include "cppl/source/representation.hpp"
#include "cppl/vir/capability.hpp"
#include "cppl/vir/expr.hpp"
#include "cppl/vir/ids.hpp"
#include "cppl/vir/module.hpp"
#include "cppl/vir/place.hpp"
#include "cppl/vir/structure.hpp"
#include "cppl/vir/types.hpp"
#include "definedness.hpp"
#include "exact_counts.hpp"
#include "generate_detail.hpp"
#include "lowering.hpp"
#include "math_collections.hpp"
#include "value_names.hpp"
#include "walks.hpp"

#include <algorithm>
#include <cstddef>
#include <cstdint>
#ifdef CPPL_CAPTURE_REPLAY
#include <cstdlib>
#endif
#include <expected>
#include <map>
#include <optional>
#include <set>
#include <string>
#include <utility>
#include <variant>
#include <vector>

namespace cppl::obligations {

using detail::generation::Body;
using detail::generation::claimed_proposition;
using detail::generation::discharge_path_claims;
using detail::generation::identify;
using detail::generation::lower_proposition;
using detail::generation::lower_type;
using detail::generation::make_rewrite_context;
using detail::generation::prove;
using detail::generation::quantify_over;
using detail::generation::report;
using detail::generation::TermLowering;

namespace {

using detail::collect_callees;
using detail::Failure;

// Every function `expression` calls, at any depth: under a quantifier or a
// connective too, as a precondition may.
void every_callee(const vir::Expr& expression, std::set<std::string>& callees) {
    if (const auto* call = std::get_if<vir::Call>(&expression.node); call && !call->formal_membership) {
        callees.insert(call->callee.usr);
    }
    std::visit(
        [&callees](const auto& node) {
            const auto search = [&callees](const std::vector<vir::Expr>& children) {
                for (const vir::Expr& child : children) {
                    every_callee(child, callees);
                }
            };
            if constexpr (requires { node.operands; }) {
                search(node.operands);
            }
            if constexpr (requires { node.arguments; }) {
                search(node.arguments);
            }
            if constexpr (requires { node.extent; }) {
                search(node.extent);
            }
            if constexpr (requires { node.body; }) {
                search(node.body);
            }
        },
        expression.node);
}

using detail::DefinitionMap;

} // namespace

std::optional<kernel::Proposition> rewrite_context(const kernel::Proposition& goal, const kernel::Term& target) {
    return make_rewrite_context(goal, target);
}

std::optional<kernel::Type> detail::core_type(const vir::Type& type) {
    return lower_type(type);
}

std::expected<kernel::Term, detail::Failure> detail::lower_value(const vir::Expr& expression,
                                                                 const DefinitionMap& definitions, std::size_t binders,
                                                                 const CallBindings* calls,
                                                                 const VersionBindings* versions,
                                                                 const OpaqueBindings* opaque, Guarded guarded) {
    TermLowering lowering(definitions, binders, calls, versions, opaque);
    if (guarded != nullptr) {
        lowering.specifying(*guarded);
    }
    return lowering.lower(expression);
}

std::expected<kernel::Proposition, detail::Failure> detail::lower_predicate(const vir::Expr& expression,
                                                                            const Program& program,
                                                                            const DefinitionMap& definitions,
                                                                            std::size_t binders) {
    return lower_proposition(expression, program, definitions, binders);
}

ObligationId detail::identify_goal(const kernel::Context& context, const std::string& subject,
                                   const kernel::Proposition& goal) {
    return identify(context, subject, goal);
}

ObligationId identify_impossibility(Origin origin, const kernel::Context& context, const std::string& subject,
                                    const kernel::Proposition& goal, std::uint64_t position) {
    source::Hasher hasher;
    hasher.update_field("impossibility-v1");
    hasher.update_field(describe(origin));
    hasher.update_field(identify(context, subject, goal).digest.to_short_hex(64));
    hasher.update_u64(position);
    return ObligationId{hasher.finish()};
}

Program generate_from_vir(const vir::Module& module, const GenerationInputs& inputs, diagnostics::Engine& engine,
                          const Imports& imports, const CaseAutomation& automation, std::vector<ProofTrace>* traces) {
    Program program;
    if (const auto error = vir::check_structure(module)) {
        report(engine, diagnostics::Category::Internal, error->location, "malformed VIR: " + error->reason);
        return program;
    }
    program.observations = detail::names::observations_of(module);
    if (inputs.unknown_causes != nullptr) {
        program.unknown_causes = *inputs.unknown_causes;
    }
    DefinitionMap definitions;
    std::map<std::string, Failure> deferred;
    // A verified pure function whose body is not a definition only for its
    // shape may be characterized by its contract once that is established
    // (SPEC.md SPECEXPR-006).
    for (const DefinitionRefusal& rejected : inputs.rejected_functions) {
        if (rejected.shape) {
            program.shaped.insert(rejected.symbol.usr);
        }
    }

    // Definitions are admitted in dependency order. The kernel only accepts a
    // definition whose callees are already present, which is what keeps the
    // definition graph acyclic and normalization terminating.
    //
    // A verified pure function whose contract states preconditions is a
    // definition too, guarded by them: only an application that owes them may
    // unfold it (SPEC.md PURE-008). Any other function stating preconditions
    // is not one, since only a verified caller's body owes them.
    std::vector<const vir::Function*> pending;
    for (const vir::Function& function : module.functions) {
        if (function.purity == vir::Purity::Pure && function.returned_value.has_value()) {
            pending.push_back(&function);
        } else if (function.contract.has_value() && !function.contract->preconditions.empty()) {
            deferred.emplace(
                function.symbol.usr,
                Failure{"call-site preconditions require a verified caller body", function.range.begin, {}});
        }
    }

    // Why a definition a law reaches for is not available to the core.
    const auto explain = [&inputs, &deferred, &program](const Failure& failure) {
        std::string note;
        if (failure.missing_symbol.empty()) {
            return note;
        }
        if (const auto rejection = std::ranges::find_if(
                inputs.rejected_functions,
                [&](const DefinitionRefusal& entry) { return entry.symbol.usr == failure.missing_symbol; });
            rejection != inputs.rejected_functions.end()) {
            note = "'" + rejection->name + "' was not admitted because " + rejection->reason;
        } else if (const auto deferral = deferred.find(failure.missing_symbol); deferral != deferred.end()) {
            note = deferral->second.reason;
        } else if (const GuardedDefinition* guarded = program.guarded_definition(failure.missing_symbol)) {
            note = "'" + guarded->name +
                   "' states preconditions, so the formal core unfolds it only where a specification that applies "
                   "it owes them: a contract clause, a law, a proof's proposition, a refinement's predicate or a "
                   "loop invariant (SPEC.md PURE-008)";
        } else {
            note = "it is not marked pure, so it is not a definition the formal core may unfold";
        }
        return note;
    };

    // A refinement type's predicate, stated once so every site a value enters
    // that type can ask for it (SPEC.md 17.2). It is a proposition over the
    // declaration's indices and the value, and it becomes an obligation only
    // where a value actually enters the type - a declaration asserts nothing.
    std::size_t next_refinement = 0;
    const auto state_refinements = [&](bool final) {
        for (; next_refinement < module.refinements.size(); ++next_refinement) {
            const auto& refinement = module.refinements[next_refinement];
            RefinementPredicate stated;
            stated.name = refinement.name;
            stated.identity = refinement.identity;
            stated.statement = vir::describe(refinement.predicate);
            bool modeled = true;
            for (const auto& index : refinement.indices) {
                const std::optional<kernel::Type> type = detail::core_type(index.type);
                if (!type.has_value()) {
                    report(engine, diagnostics::Category::UnsupportedSemantics, refinement.range.begin,
                           "refinement type '" + refinement.name + "' has an index of type '" +
                               vir::describe(index.type) + "', which the formal core does not represent");
                    modeled = false;
                    break;
                }
                stated.parameters.push_back(*type);
            }
            if (!modeled) {
                continue;
            }
            const std::optional<kernel::Type> base = detail::core_type(refinement.base);
            if (!base.has_value()) {
                report(engine, diagnostics::Category::UnsupportedSemantics, refinement.range.begin,
                       "refinement type '" + refinement.name + "' refines '" + vir::describe(refinement.base) +
                           "', which the formal core does not represent");
                continue;
            }
            stated.parameters.push_back(*base);

            auto predicate = lower_proposition(refinement.predicate, program, definitions, stated.parameters.size());
            if (!predicate) {
                if (!final)
                    break;
                report(engine, diagnostics::Category::UnsupportedSemantics, predicate.error().location,
                       "refinement type '" + refinement.name +
                           "' cannot be stated to the formal core: " + predicate.error().reason,
                       explain(predicate.error()));
                continue;
            }
            stated.predicate = std::move(*predicate);
            stated.verification_carrier = refinement.base;
            // The indices and carrier have their own verification types. Build
            // their exact membership from earlier resolved declarations. No
            // self-reference or not-yet-defined family can become a premise.
            for (std::size_t i = 0; i < refinement.indices.size(); ++i) {
                const auto term = kernel::Term::variable(kernel::parameter_reference(stated.parameters.size(), i));
                auto required = detail::contracts::membership(program, refinement.indices[i].type, term);
                if (!required) {
                    report(engine, diagnostics::Category::UnsupportedSemantics, refinement.range.begin,
                           "refinement type '" + refinement.name +
                               "' has an unresolved index domain: " + required.error().reason);
                    modeled = false;
                    break;
                }
                stated.index_requirements =
                    detail::conjoined(std::move(stated.index_requirements), std::move(*required));
            }
            if (!modeled)
                continue;
            auto carrier =
                detail::contracts::membership(program, refinement.base, kernel::Term::variable(kernel::VarIndex{0}));
            if (!carrier) {
                report(engine, diagnostics::Category::UnsupportedSemantics, refinement.range.begin,
                       "refinement type '" + refinement.name +
                           "' has an unresolved carrier domain: " + carrier.error().reason);
                continue;
            }
            if (*carrier)
                stated.predicate = kernel::Proposition::conjunction(std::move(**carrier), std::move(stated.predicate));
            // A validation runs the predicate on whatever value it is given, so an
            // operation C++ defines only under a condition on its operands would
            // make the test itself undefined for some value (SPEC.md
            // RUNTIMECHECK-020, ARITH-010).
            if (const auto site = detail::first_definedness_site(refinement.predicate, &program.guarded)) {
                stated.unvalidatable = site->kind == detail::Definedness::Precondition
                                           ? "its predicate applies '" + site->applied->name +
                                                 "', whose preconditions testing some value would not meet"
                                           : "its predicate evaluates an operation C++ defines only under a condition "
                                             "on its operands, so testing some value would have undefined behavior";
            }
            // A validation tests the predicate this declaration states, which is
            // membership only where the base type adds none of its own.
            if (!refinement.base.refinements.empty()) {
                stated.unvalidatable = "its base type is itself a refinement type, whose predicate a validation of '" +
                                       refinement.name + "' would not test";
            }
            program.refinements.push_back(std::move(stated));
        }
    };

    std::uint32_t next_definition = 0;
    bool progress = true;
    while (progress) {
        progress = false;
        for (auto candidate = pending.begin(); candidate != pending.end();) {
            const vir::Function& function = **candidate;

            const bool verified = function.contract.has_value();
            const vir::Expr& defined =
                function.definition.has_value() ? *function.definition : *function.returned_value;
            const std::vector<vir::Expr> none;
            const std::vector<vir::Expr>& preconditions = verified ? function.contract->preconditions : none;
            std::set<std::string> callees;
            collect_callees(defined, callees);
            for (const vir::Expr& precondition : preconditions) {
                every_callee(precondition, callees);
            }
            const bool ready = std::ranges::all_of(callees, [&](const std::string& callee) {
                return definitions.contains(callee) || program.guarded_definition(callee) != nullptr;
            });
            if (!ready) {
                ++candidate;
                continue;
            }

            // DEP-009, REFINE-007. The implicit domain of a refined
            // parameter is a call requirement too. Wait for its predicate,
            // including predicates that use earlier pure definitions.
            std::optional<kernel::Proposition> domain;
            bool available = true;
            for (std::size_t i = 0; i < function.parameters.size(); ++i) {
                const auto& type = function.parameters[i].type;
                if (!detail::math_collections::requires_membership(type))
                    continue;
                auto member = detail::contracts::membership(
                    program, type, kernel::Term::variable(kernel::parameter_reference(function.parameters.size(), i)));
                if (!member) {
                    available = false;
                    break;
                }
                domain = detail::conjoined(std::move(domain), std::move(*member));
            }
            if (!available) {
                ++candidate;
                continue;
            }

            // A definition that is not verified owes nothing where it is
            // applied, and nothing checks its body: one applying a guarded
            // definition would apply it where nothing owes its preconditions.
            // A verified body owes them at the call, as any verified call.
            if (!verified) {
                std::set<std::string> applied;
                collect_callees(defined, applied);
                const auto guarded = std::ranges::find_if(
                    applied, [&](const std::string& callee) { return program.guarded_definition(callee) != nullptr; });
                if (guarded != applied.end()) {
                    deferred.emplace(function.symbol.usr,
                                     Failure{"it applies '" + program.guarded_definition(*guarded)->name +
                                                 "', whose preconditions only a verified caller owes, and a pure "
                                                 "function that is not verified is a total definition, which owes "
                                                 "nothing where it is applied (SPEC.md ARITH-011, PURE-008)",
                                             function.range.begin,
                                             {}});
                    candidate = pending.erase(candidate);
                    progress = true;
                    continue;
                }
            }

            // A definition is a total function the kernel unfolds wherever it
            // is called, with nothing owed at the call. An operation C++
            // defines only under a condition would then run unchecked, so a
            // body that evaluates one is not a definition (SPEC.md ARITH-011).
            if (const auto site = detail::first_definedness_site(defined)) {
                deferred.emplace(
                    function.symbol.usr,
                    Failure{"its body evaluates an operation C++ defines only under a condition (" +
                                detail::explain(*site).front() +
                                "), and a pure function is a total definition of the formal core, which owes none",
                            site->operation->provenance.range.begin,
                            {}});
                candidate = pending.erase(candidate);
                progress = true;
                continue;
            }
            TermLowering lowering(definitions, function.parameters.size());
            if (verified) {
                lowering.applying(program.guarded);
            }
            std::expected<kernel::Term, Failure> body = lowering.lower(defined);
            if (!body) {
                deferred.emplace(function.symbol.usr, body.error());
                candidate = pending.erase(candidate);
                progress = true;
                continue;
            }

            // What an application owes: each precondition, as a specification
            // states it, so one applying another guarded definition owes that
            // one's too. The function is not yet a definition, so a
            // precondition applying it is refused rather than owed forever.
            std::optional<kernel::Proposition> guard = std::move(domain);
            std::string statement = guard ? "its parameters' refinements" : "";
            bool stated = true;
            for (const vir::Expr& precondition : preconditions) {
                auto lowered = lower_proposition(precondition, program, definitions, function.parameters.size());
                if (!lowered) {
                    if (next_refinement < module.refinements.size()) {
                        available = false;
                        break;
                    }
                    deferred.emplace(
                        function.symbol.usr,
                        Failure{"its precondition cannot be stated to the formal core: " + lowered.error().reason,
                                lowered.error().location,
                                {}});
                    stated = false;
                    break;
                }
                guard = guard ? kernel::Proposition::conjunction(std::move(*guard), std::move(*lowered))
                              : std::move(*lowered);
                statement += (statement.empty() ? "" : " && ") + vir::describe(precondition);
            }
            if (!available) {
                ++candidate;
                continue;
            }
            if (!stated) {
                candidate = pending.erase(candidate);
                progress = true;
                continue;
            }

            kernel::Definition definition;
            definition.id = kernel::DefId{next_definition};
            definition.name = function.qualified_name;
            const std::optional<kernel::Type> result_type = lower_type(function.result);
            if (!result_type.has_value()) {
                deferred.emplace(function.symbol.usr,
                                 Failure{"the result type has no core representation", function.range.begin, {}});
                candidate = pending.erase(candidate);
                progress = true;
                continue;
            }
            definition.result = *result_type;
            for (const vir::Parameter& parameter : function.parameters) {
                const std::optional<kernel::Type> type = lower_type(parameter.type);
                if (!type.has_value()) {
                    definition.parameters.clear();
                    break;
                }
                definition.parameters.push_back(*type);
            }

            if (definition.parameters.size() != function.parameters.size()) {
                deferred.emplace(function.symbol.usr,
                                 Failure{"a parameter type has no core representation", function.range.begin, {}});
                candidate = pending.erase(candidate);
                progress = true;
                continue;
            }

            definition.body = std::move(*body);
            std::vector<kernel::Type> parameters = definition.parameters;
            if (auto admitted = program.context.define(std::move(definition)); !admitted) {
                deferred.emplace(function.symbol.usr,
                                 Failure{kernel::describe(admitted.error().kind) + ": " + admitted.error().detail,
                                         function.range.begin,
                                         {}});
            } else if (guard.has_value()) {
                program.guarded.push_back(GuardedDefinition{function.symbol.usr, function.qualified_name,
                                                            kernel::DefId{next_definition}, std::move(parameters),
                                                            std::move(*guard), std::move(statement)});
                ++next_definition;
            } else {
                definitions.emplace(function.symbol.usr, kernel::DefId{next_definition});
                ++next_definition;
            }

            candidate = pending.erase(candidate);
            progress = true;
        }
        // The two kinds of declaration share one dependency order.
        // Each successful pass consumes at least one declaration. Never
        // supply an unfinished predicate to break a cycle.
        if (!progress && next_refinement < module.refinements.size()) {
            const auto before = next_refinement;
            state_refinements(false);
            progress = next_refinement != before;
        }
    }

    for (const vir::Function* function : pending) {
        deferred.emplace(function->symbol.usr, Failure{"its definition is recursive, or depends on a definition that "
                                                       "could not be admitted",
                                                       function->range.begin,
                                                       {}});
    }

    // PURE-005, PURE-007, PURE-008, ARITH-011. Only unconditional calls
    // can disappear in the bridge. Guarded calls remain in the index
    // and must resolve independently at every membership application.
    if (inputs.required_index_definitions) {
        for (const auto& [usr, location] : *inputs.required_index_definitions) {
            if (!definitions.contains(usr)) {
                report(engine, diagnostics::Category::UnsupportedSemantics, location,
                       "a collection index requires a total pure definition (SPEC.md DEP-009, ARITH-011)",
                       explain(Failure{"", location, usr}));
                return {};
            }
        }
    }

    state_refinements(true);

    // A proposition may apply any law stated before it (SPEC.md LAW-003). Each
    // is known by name from here on, and by what it states once that is set.
    for (const auto& [symbol, identity] : inputs.law_symbols) {
        const auto law = std::ranges::find(module.laws, identity, &vir::Law::id);
        if (law != module.laws.end())
            program.law_statements.push_back(
                LawStatement{identity, symbol, law->name, law->parameters.size(), std::nullopt, std::nullopt});
    }

    for (const vir::Law& law : module.laws) {
        std::expected<kernel::Proposition, Failure> conclusion =
            lower_proposition(law.proposition, program, definitions, law.parameters.size());
        if (!conclusion) {
            report(engine, diagnostics::Category::UnsupportedSemantics,
                   conclusion.error().location.is_valid() ? conclusion.error().location : law.proposition_range.begin,
                   "law '" + law.name + "' cannot be stated to the formal core: " + conclusion.error().reason,
                   explain(conclusion.error()));
            continue;
        }

        kernel::Proposition goal = std::move(*conclusion);

        // A precondition asserts nothing. It is what the conclusion is stated
        // under, so a law that has one states the implication between them
        // (GRAMMAR.md 3).
        if (law.premise.has_value()) {
            std::expected<kernel::Proposition, Failure> premise =
                lower_proposition(*law.premise, program, definitions, law.parameters.size());
            if (!premise) {
                report(engine, diagnostics::Category::UnsupportedSemantics,
                       premise.error().location.is_valid() ? premise.error().location : law.premise_range.begin,
                       "the precondition of law '" + law.name +
                           "' cannot be stated to the formal core: " + premise.error().reason,
                       explain(premise.error()));
                continue;
            }
            goal = kernel::Proposition::implication(std::move(*premise), std::move(goal));
        }

        auto ranged = detail::generation::range_dependent_parameters(program, definitions, law.parameters,
                                                                     law.dependent_parameters, std::move(goal));
        if (!ranged) {
            report(engine, diagnostics::Category::UnsupportedSemantics, law.range.begin,
                   "law '" + law.name + "' has an invalid dependent signature: " + ranged.error().reason);
            continue;
        }
        std::string unrepresented;
        std::optional<kernel::Proposition> quantified =
            quantify_over(program, law.parameters, std::move(*ranged), unrepresented, &law.proposition);
        if (!quantified.has_value()) {
            report(engine, diagnostics::Category::UnsupportedSemantics, law.range.begin,
                   "law '" + law.name + "' quantifies over '" + unrepresented +
                       "', which the formal core does not represent");
            continue;
        }
        goal = std::move(*quantified);
        // An application of this law from here on states this goal. A law
        // whose requirement cannot be stated is left unstated to the laws
        // after it: an application of it is refused by name.
        if (const auto stated = std::ranges::find(program.law_statements, law.id, &LawStatement::law);
            stated != program.law_statements.end()) {
            if (auto required = detail::generation::law_requirements(law, program, definitions)) {
                stated->required = std::move(*required);
                stated->statement = goal;
            }
        }

        Obligation obligation;
        obligation.law = law.id;
        obligation.subject = law.name;
        obligation.origin = Origin::LawProposition;
        obligation.range = law.range;
        obligation.trusted = law.trusted;
        obligation.id = identify(program.context, law.name, goal);
        obligation.goal = std::move(goal);
        detail::generation::explain_binders(law, obligation);
        program.obligations.push_back(std::move(obligation));

        // A premise is well defined before it is assumed: each `expects`
        // clause under the clauses before it, never by what it or a later one
        // states (SPEC.md CONTRACT-024, SPECEXPR-007).
        auto owed = detail::generation::premise_requirements(law, program, definitions);
        if (!owed) {
            report(engine, diagnostics::Category::UnsupportedSemantics,
                   owed.error().location.is_valid() ? owed.error().location : law.premise_range.begin,
                   "the precondition of law '" + law.name +
                       "' cannot be stated to the formal core: " + owed.error().reason,
                   explain(owed.error()));
        } else if (owed->has_value()) {
            Obligation defined;
            defined.origin = Origin::DefinedBehavior;
            defined.subject = law.name + " premise definedness";
            defined.range = law.premise_range;
            defined.goal = std::move(**owed);
            defined.id = identify(program.context, defined.subject, defined.goal);
            defined.explanation.push_back("each 'expects' clause of law '" + law.name +
                                          "' must be well defined under the clauses before it");
            for (const auto& parameter : law.parameters)
                defined.binder_names.push_back(parameter.name);
            program.obligations.push_back(std::move(defined));
        }
    }

    // A trusted law admitting a memory proposition is an explicit assumption
    // with no kernel proposition, so it is recorded with an identity derived
    // from what it states rather than as an obligation (SPEC.md TRUSTED-003,
    // TRUST.md TCB-TRUST-005). The pointer is identified by its position among
    // the law's parameters. A premise or a count is hashed as written, so
    // renaming a parameter they mention yields a new identity: that errs
    // toward invalidating an assumption, never toward keeping a changed one
    // (TCB-TRUST-006).
    for (const vir::MemoryAssumption& assumption : module.memory_assumptions) {
        source::Hasher hasher;
        hasher.update_field("trusted-memory-proposition-v11-report-only");
        hasher.update_field(assumption.name);
        // Bind the report to the checked context as well as the written
        // statement. A changed definition used by a premise must not retain
        // the earlier assumption identity. This is report metadata, never a
        // new premise in the logical kernel.
        const auto context_identity =
            identify(program.context, "trusted-memory-context", kernel::Proposition::falsity());
        hasher.update_field(context_identity.digest.to_short_hex(64));
        hasher.update_field(assumption.range.begin.file);
        hasher.update_field(std::to_string(assumption.range.begin.line));
        hasher.update_field(std::to_string(assumption.range.begin.column));
        hasher.update_field(std::to_string(assumption.parameters.size()));
        std::size_t type_budget = 8192;
        const auto hash_type = [&](const auto& recurse, const vir::Type& type, unsigned depth = 0) -> bool {
            if (depth > 32 || type_budget == 0)
                return false;
            --type_budget;
            hasher.update_field(std::to_string(type.node.index()));
            hasher.update_field(vir::describe(type));
            hasher.update_field(type.representation.identity);
            hasher.update_field(std::to_string(static_cast<unsigned>(type.representation.kind)));
            hasher.update_field(type.representation.rejection);
            hasher.update_field(std::to_string(type.representation.components.size()));
            for (const auto& component : type.representation.components) {
                hasher.update_field(component.name);
                hasher.update_field(component.accessible ? "accessible" : "inaccessible");
            }
            hasher.update_field(std::to_string(type.refinements.size()));
            for (const auto& refinement : type.refinements) {
                hasher.update_field(refinement.identity);
                hasher.update_field(refinement.name);
                hasher.update_field(std::to_string(refinement.arguments.size()));
                for (const auto& index : refinement.arguments)
                    hasher.update_field(index.text());
                if (!refinement.bindings.empty()) {
                    hasher.update_field("bound-indices");
                    hasher.update_field(std::to_string(refinement.bindings.size()));
                    const auto write_index = [&](const auto& self, const source::BoundIndex& binding) -> void {
                        hasher.update_field(std::to_string(binding.slot));
                        hasher.update_field(std::to_string(binding.parameter));
                        hasher.update_field(std::to_string(binding.width));
                        hasher.update_field(binding.is_signed ? "signed" : "unsigned");
                        hasher.update_field(binding.boolean ? "boolean" : "integer");
                        hasher.update_field(std::to_string(static_cast<unsigned>(binding.operation)));
                        if (binding.operation == source::IndexOperation::GuardedCall)
                            hasher.update_field(binding.callee);
                        hasher.update_field(std::to_string(binding.literal));
                        hasher.update_field(std::to_string(binding.operands.size()));
                        for (const auto& operand : binding.operands)
                            self(self, operand);
                    };
                    for (const auto& binding : refinement.bindings)
                        write_index(write_index, binding);
                }
            }
            hasher.update_field(std::to_string(type.representation.enumerators.size()));
            for (const auto& e : type.representation.enumerators) {
                hasher.update_field(e.name);
                hasher.update_field(std::to_string(e.value));
            }
            if (const auto* product = std::get_if<vir::ValueType>(&type.node)) {
                hasher.update_field(std::to_string(product->projections.size()));
                for (const auto& component : product->projections)
                    if (!recurse(recurse, component, depth + 1))
                        return false;
            }
            return true;
        };
        bool types_resolved = true;
        for (const vir::Parameter& parameter : assumption.parameters) {
            if (!hash_type(hash_type, parameter.type)) {
                types_resolved = false;
                break;
            }
            hasher.update_field(std::to_string(static_cast<unsigned>(parameter.passing)));
        }
        if (!types_resolved) {
            report(engine, diagnostics::Category::UnsupportedSemantics, assumption.range.begin,
                   "trusted memory law '" + assumption.name + "' exceeds the representation metadata limit");
            continue;
        }
        // Close every value obligation under the same ordered domain as a
        // logical Law. Index requirements precede the corresponding guard.
        const auto close_memory = [&](kernel::Proposition body,
                                      std::string& reason) -> std::optional<kernel::Proposition> {
            auto ranged = detail::generation::range_dependent_parameters(
                program, definitions, assumption.parameters, assumption.dependent_parameters, std::move(body));
            if (!ranged) {
                reason = ranged.error().reason;
                return std::nullopt;
            }
            return quantify_over(program, assumption.parameters, std::move(*ranged), reason);
        };
        std::string unrepresented_domain;
        auto closed_domain = close_memory(
            kernel::Proposition::implication(kernel::Proposition::falsity(), kernel::Proposition::falsity()),
            unrepresented_domain);
        if (!closed_domain) {
            report(engine, diagnostics::Category::UnsupportedSemantics, assumption.range.begin,
                   "trusted memory law '" + assumption.name + "' has an unrepresented domain: " + unrepresented_domain);
            continue;
        }
        hasher.update_field(identify(program.context, "trusted-memory-domain", *closed_domain).digest.to_hex());
        std::vector<Obligation> extent_obligations;
        std::string conditions;
        if (!assumption.dependent_parameters.empty()) {
            // Even an unconditional, count-free grant owes defined indices.
            // The body is a tautology. Only the domain contributes requirements.
            Obligation domain;
            domain.origin = Origin::DefinedBehavior;
            domain.subject = "trusted memory law " + assumption.name + " parameter domain";
            domain.range = assumption.range;
            domain.goal = std::move(*closed_domain);
            domain.id = identify(program.context, domain.subject, domain.goal);
            for (const auto& parameter : assumption.parameters)
                domain.binder_names.push_back(parameter.name);
            extent_obligations.push_back(std::move(domain));
            hasher.update_field("indexed-domain");
            hasher.update_field(std::to_string(assumption.dependent_parameters.size()));
            for (const auto& membership : assumption.dependent_parameters) {
                // close_memory checked each application and its declaration.
                const auto& call = std::get<vir::Call>(membership.node);
                hasher.update_field(*call.formal_membership);
                const auto description = vir::describe(membership);
                hasher.update_field(description);
                conditions += (conditions.empty() ? "" : " && ") + description;
            }
        }
        hasher.update_field(assumption.premise.has_value() ? "premise" : "unconditional");
        hasher.update_field(assumption.premise.has_value() ? vir::describe(*assumption.premise) : std::string{});
        std::optional<kernel::Proposition> premise;
        if (assumption.premise) {
            conditions += (conditions.empty() ? "" : " && ") + vir::describe(*assumption.premise);
            auto resolved =
                detail::lower_predicate(*assumption.premise, program, definitions, assumption.parameters.size());
            if (!resolved) {
                report(engine, diagnostics::Category::UnsupportedSemantics, assumption.range.begin,
                       "trusted memory law '" + assumption.name +
                           "' has a premise that cannot be stated: " + resolved.error().reason);
                continue;
            }
            std::string unrepresented;
            auto closed = close_memory(*resolved, unrepresented);
            if (!closed) {
                report(engine, diagnostics::Category::UnsupportedSemantics, assumption.range.begin,
                       "trusted memory law '" + assumption.name +
                           "' has an unrepresented premise telescope: " + unrepresented);
                continue;
            }
            hasher.update_field(identify(program.context, "trusted-memory-premise", *closed).digest.to_hex());
            premise = std::move(*resolved);
            auto required = detail::generation::lower_proposition_requirements(
                *assumption.premise, program, definitions, assumption.parameters.size());
            if (!required) {
                report(engine, diagnostics::Category::UnsupportedSemantics, assumption.range.begin,
                       "trusted memory law '" + assumption.name +
                           "' has unresolved premise definedness: " + required.error().reason);
                continue;
            }
            if (*required) {
                auto total = close_memory(std::move(**required), unrepresented);
                if (!total) {
                    report(engine, diagnostics::Category::UnsupportedSemantics, assumption.range.begin,
                           "trusted memory law '" + assumption.name +
                               "' has an unrepresented premise requirement: " + unrepresented);
                    continue;
                }
                Obligation premise_goal;
                premise_goal.origin = Origin::DefinedBehavior;
                premise_goal.subject = "trusted memory law " + assumption.name + " premise definedness";
                premise_goal.range = assumption.premise->provenance.range;
                premise_goal.goal = std::move(*total);
                premise_goal.id = identify(program.context, premise_goal.subject, premise_goal.goal);
                for (const auto& parameter : assumption.parameters)
                    premise_goal.binder_names.push_back(parameter.name);
                hasher.update_field(premise_goal.id.digest.to_hex());
                extent_obligations.push_back(std::move(premise_goal));
            }
        }
        if (assumption.capabilities.empty() || std::ranges::any_of(assumption.capabilities, [&](const auto& cap) {
                return (cap.kind != vir::CapabilityKind::Readable && cap.kind != vir::CapabilityKind::Writable) ||
                       cap.origin != vir::CapabilityOrigin::TrustedLaw || cap.trusted_law != assumption.name ||
                       cap.place.root.kind != vir::PlaceRoot::Kind::Parameter ||
                       cap.place.root.id >= assumption.parameters.size() || cap.nullable ||
                       cap.place.root.version != 0 || !cap.place.path.empty() || cap.extent.size() > 1 ||
                       (assumption.parameters[cap.place.root.id].type.representation.kind !=
                            source::RepresentationKind::Pointer &&
                        assumption.parameters[cap.place.root.id].type.representation.kind !=
                            source::RepresentationKind::Span);
            })) {
            report(engine, diagnostics::Category::UnsupportedSemantics, assumption.range.begin,
                   "trusted memory law '" + assumption.name + "' has malformed capability metadata");
            continue;
        }
        hasher.update_field(std::to_string(assumption.capabilities.size()));
        std::string statement;
        bool resolved_extents = true;
        std::size_t extent_number = 0;
        for (const vir::Capability& capability : assumption.capabilities) {
            hasher.update_field(vir::describe(capability.kind));
            hasher.update_field(capability.nullable ? "nullable" : "nonnull");
            hasher.update_field(capability.location.file);
            hasher.update_field(std::to_string(capability.location.line));
            hasher.update_field(std::to_string(capability.location.column));
            hasher.update_field(std::to_string(static_cast<unsigned>(capability.place.root.kind)));
            hasher.update_field(std::to_string(capability.place.root.id));
            hasher.update_field(std::to_string(capability.place.root.version));
            hasher.update_field(std::to_string(capability.place.path.size()));
            for (const auto& step : capability.place.path) {
                hasher.update_field(std::to_string(static_cast<unsigned>(step.kind)));
                hasher.update_field(std::to_string(step.index));
                hasher.update_field(std::to_string(step.symbol));
            }
            hasher.update_field(std::to_string(capability.extent.size()));
            for (const auto& extent : capability.extent) {
                if (!hash_type(hash_type, extent.type)) {
                    resolved_extents = false;
                    break;
                }
                hasher.update_field(vir::describe(extent));
                const auto type = detail::core_type(extent.type);
                const auto lower_extent = [&](const vir::Expr& expression) {
                    return detail::lower_value(expression, definitions, assumption.parameters.size(), nullptr, nullptr,
                                               nullptr, &program.guarded);
                };
                auto lowered = lower_extent(extent);
                auto defined = detail::definedness_of(extent, lower_extent, &program.guarded, &program);
                if (!type || !type->is_integer() || !lowered || !defined) {
                    resolved_extents = false;
                    break;
                }
                auto member = detail::contracts::membership(program, extent.type, *lowered);
                if (!member) {
                    resolved_extents = false;
                    break;
                }
                hasher.update_field("resolved-core-term");
                std::string identity_failure;
                auto identity_goal =
                    close_memory(kernel::Proposition::equality(*type, *lowered, *lowered), identity_failure);
                if (!identity_goal) {
                    resolved_extents = false;
                    break;
                }
                hasher.update_field(
                    identify(program.context, "trusted-memory-extent-term", *identity_goal).digest.to_hex());
                hasher.update_field(kernel::describe(*lowered));
                hasher.update_field(*defined ? kernel::describe(**defined) : "total-extent-expression");
                // Trust admits the memory proposition, not the definedness
                // of a C++ arithmetic expression used to describe its range.
                // Check the count in ordinary value logic with no trusted
                // memory assumption in the proof context.
                auto valid = detail::exact_counts::nonnegative(
                    detail::exact_counts::value(type->integer_type(), std::move(*lowered)));
                if (*member)
                    valid = kernel::Proposition::conjunction(std::move(**member), std::move(valid));
                if (*defined)
                    valid = kernel::Proposition::conjunction(std::move(**defined), std::move(valid));
                if (premise)
                    valid = kernel::Proposition::implication(*premise, std::move(valid));
                std::string unrepresented;
                auto closed = close_memory(std::move(valid), unrepresented);
                if (!closed) {
                    resolved_extents = false;
                    break;
                }
                Obligation extent_goal;
                extent_goal.origin = Origin::DefinedBehavior;
                extent_goal.subject =
                    "trusted memory law " + assumption.name + " extent " + std::to_string(++extent_number);
                extent_goal.range = extent.provenance.range;
                extent_goal.goal = std::move(*closed);
                extent_goal.id = identify(program.context, extent_goal.subject, extent_goal.goal);
                for (const auto& parameter : assumption.parameters)
                    extent_goal.binder_names.push_back(parameter.name);
                hasher.update_field(extent_goal.id.digest.to_short_hex(64));
                extent_obligations.push_back(std::move(extent_goal));
            }
            statement += (statement.empty() ? "" : " && ") + vir::describe(capability);
        }
        if (!resolved_extents) {
            report(engine, diagnostics::Category::UnsupportedSemantics, assumption.range.begin,
                   "trusted memory law '" + assumption.name + "' has an extent that cannot be represented");
            continue;
        }
        if (!conditions.empty()) {
            statement.insert(0, "(" + conditions + ") ==> (");
            statement += ")";
        }
        // Publish these obligations only once every capability in the law is
        // resolved. A partial law cannot leave a misleading proof inventory.
        for (auto& extent_goal : extent_obligations)
            program.obligations.push_back(std::move(extent_goal));
        program.memory_rules.push_back(assumption);
        program.memory_assumptions.push_back(TrustedMemoryAssumption{assumption.name, ObligationId{hasher.finish()},
                                                                     assumption.range.begin, std::move(statement)});
    }

    detail::generate_contracts(module, definitions, program, engine, explain, imports);

    // Direct proves (P) declarations have their own obligations. They never
    // become synthetic Laws or enter the automatic-proof fallback path.
    for (const auto& proof : module.proofs) {
        if (proof.law)
            continue;
        auto proposition = lower_proposition(proof.proposition, program, definitions, proof.parameters.size());
        if (!proposition) {
            report(engine, diagnostics::Category::UnsupportedSemantics, proposition.error().location,
                   "proof '" + proof.name + "' cannot be stated to the formal core: " + proposition.error().reason,
                   explain(proposition.error()));
            continue;
        }
        auto ranged = detail::generation::range_dependent_parameters(
            program, definitions, proof.parameters, proof.dependent_parameters, std::move(*proposition));
        if (!ranged) {
            report(engine, diagnostics::Category::UnsupportedSemantics, proof.range.begin,
                   "proof '" + proof.name + "' has an invalid dependent signature: " + ranged.error().reason);
            continue;
        }
        std::string unrepresented;
        auto goal = quantify_over(program, proof.parameters, std::move(*ranged), unrepresented, &proof.proposition);
        if (!goal) {
            report(engine, diagnostics::Category::UnsupportedSemantics, proof.range.begin,
                   "proof '" + proof.name + "' quantifies over an unsupported type: " + unrepresented);
            continue;
        }
        Obligation obligation;
        obligation.proof = proof.id;
        obligation.subject = proof.name;
        obligation.origin = Origin::ProofProposition;
        obligation.range = proof.range;
        obligation.id = identify(program.context, "proof:" + proof.name, *goal);
        obligation.goal = std::move(*goal);
        for (const vir::Parameter& parameter : proof.parameters) {
            obligation.binder_names.push_back(parameter.name);
        }
        program.obligations.push_back(std::move(obligation));
    }

    detail::generation::lower_proofs(module, inputs, definitions, imports, program, engine, automation, traces);
    discharge_path_claims(module, definitions, program, engine, automation);
    detail::report_obligation_coverage(module, program, definitions, engine);
    return program;
}

} // namespace cppl::obligations
