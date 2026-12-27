#pragma once

// A second pass over the body of a partial contract. The first coverage pass
// counts sites without lowering; this pass reconstructs the closed proposition
// at each site. It uses the same primitive VIR lowering, specification and
// library-summary vocabulary, but not Conditions, its scope or its emitter.
// This is an executable consistency check, not a proof of VIR lowering.
#include "aggregates.hpp"
#include "characterized.hpp"
#include "contracts_conditions.hpp"
#include "coverage_memory.hpp"
#include "coverage_paths.hpp"
#include "coverage_state.hpp"
#include "coverage_values.hpp"
#include "cppl/kernel/proposition.hpp"
#include "cppl/kernel/substitution.hpp"
#include "cppl/kernel/term.hpp"
#include "cppl/kernel/types.hpp"
#include "cppl/obligations/contracts.hpp"
#include "cppl/obligations/obligation.hpp"
#include "cppl/source/location.hpp"
#include "cppl/source/representation.hpp"
#include "cppl/vir/capability.hpp"
#include "cppl/vir/expr.hpp"
#include "cppl/vir/module.hpp"
#include "cppl/vir/place.hpp"
#include "cppl/vir/structure.hpp"
#include "cppl/vir/types.hpp"
#include "definedness.hpp"
#include "exact_counts.hpp"
#include "lowering.hpp"
#include "walks.hpp"

#include <algorithm>
#include <cstddef>
#include <cstdint>
#include <expected>
#include <map>
#include <optional>
#include <ranges>
#include <set>
#include <string>
#include <utility>
#include <variant>
#include <vector>

namespace cppl::obligations::detail::coverage_partial {

struct ActiveLoop {
    const vir::Loop* loop;
    std::vector<kernel::Type> carried;
};
struct Pending {
    const vir::Expr* expr;
    State state;
    std::vector<ActiveLoop> loops;
};

class Auditor {
  public:
    Auditor(const vir::Module& module, const vir::Function& function, const ContractVerification& plan,
            const Program& program, const DefinitionMap& definitions)
        : function_(function),
          plan_(plan),
          program_(program),
          definitions_(definitions) {
        for (const auto& f : module.functions)
            if (f.contract && (f.returned_value || f.defined_elsewhere || (f.dispatch && f.dispatch->abstract)))
                declarations_.emplace(f.symbol.usr, &f);
        for (std::size_t i = 0; i < program.contracts.size(); ++i)
            plans_.emplace(program.contracts[i].symbol, i);
    }

    std::vector<PathCoverageError> run(const vir::Module& module) {
        if (!function_.returned_value)
            return {};
        State initial;
        initial.binders = plan_.parameters;
        for (std::size_t index = 0; index < plan_.preconditions.size(); ++index) {
            const auto opened = static_cast<std::uint32_t>(initial.binders.size() - plan_.parameters.size());
            auto precondition = kernel::shift(plan_.preconditions[index], opened);
            if (index < plan_.precondition_applications.size())
                precondition = open(std::move(precondition), plan_.precondition_applications[index],
                                    parameter_values(initial), initial);
            initial.suppose(std::move(precondition));
        }
        if (!memory_requests(module, function_, plan_, program_, definitions_, initial.binders.size(),
                             [&](Origin origin, const source::SourceRange& site, kernel::Proposition goal) {
                                 return claim(initial, origin, site, std::move(goal));
                             }))
            return {{function_.range.begin, "cannot reconstruct trusted memory request"}};
        if (function_.contract) {
            for (const auto& capability : function_.contract->capabilities) {
                if (!capability.extent.empty() && !check_entry(initial, capability.extent.front(), true))
                    return {{capability.location, "cannot reconstruct entry extent"}};
            }
            for (const auto& measure : function_.contract->measures)
                if (!check_entry(initial, measure, false))
                    return {{measure.provenance.range.begin, "cannot reconstruct entry measure"}};
        }
        std::vector<Pending> pending{{&*function_.returned_value, std::move(initial), {}}};
        std::size_t steps = 0;
        while (!pending.empty() && errors_.empty()) {
            Pending next = std::move(pending.back());
            pending.pop_back();
            if (++steps > contracts::kMaxConditionSteps) {
                fail(next.expr->provenance.range.begin, "independent partial path budget exceeded");
                break;
            }
            if (!visit(*next.expr, std::move(next.state), std::move(next.loops), pending)) {
                if (errors_.empty())
                    fail(next.expr->provenance.range.begin, "cannot reconstruct partial path");
                break;
            }
        }
        if (errors_.empty()) {
            for (const auto& condition : plan_.conditions) {
                if (condition.obligation >= program_.obligations.size()) {
                    fail(function_.range.begin, "partial condition has no obligation");
                    continue;
                }
                const auto& obligation = program_.obligations[condition.obligation];
                if (coverage_paths::structural(obligation.origin) && !consumed_.contains(condition.obligation))
                    fail(obligation.range.begin, "unmatched partial proposition: " + obligation.subject);
            }
        }
        return std::move(errors_);
    }

  private:
    const vir::Function& function_;
    const ContractVerification& plan_;
    const Program& program_;
    const DefinitionMap& definitions_;
    Contracts declarations_;
    std::map<std::string, std::size_t> plans_;
    std::set<std::size_t> consumed_;
    std::vector<PathCoverageError> errors_;

    void fail(const source::SourceLocation& at, std::string message) {
        errors_.push_back({at, std::move(message)});
    }
    kernel::Proposition closed(const State& state, kernel::Proposition goal) const {
        for (const auto& event : std::views::reverse(state.events)) {
            if (const auto* type = std::get_if<kernel::Type>(&event))
                goal = kernel::Proposition::for_all(*type, std::move(goal));
            else
                goal = kernel::Proposition::implication(std::get<kernel::Proposition>(event), std::move(goal));
        }
        return contracts::quantify(plan_.parameters, std::move(goal));
    }
    bool claim(const State& state, Origin origin, const source::SourceRange& range, kernel::Proposition goal) {
        const auto expected = closed(state, std::move(goal));
        for (const auto& condition : plan_.conditions) {
            if (condition.obligation >= program_.obligations.size() || consumed_.contains(condition.obligation))
                continue;
            const auto& actual = program_.obligations[condition.obligation];
            if (actual.origin == origin && actual.range == range && !actual.trusted && actual.goal == expected &&
                condition.callees == state.dependencies) {
                consumed_.insert(condition.obligation);
                return true;
            }
        }
        fail(range.begin, "no exact partial proposition or dependency closure for " + describe(origin));
        return false;
    }
    std::vector<kernel::Term> parameter_values(const State& s) const {
        std::vector<kernel::Term> values;
        values.reserve(plan_.parameters.size());
        for (std::size_t i = 0; i < plan_.parameters.size(); ++i)
            values.push_back(kernel::Term::variable(kernel::parameter_reference(s.binders.size(), i)));
        return values;
    }
    // A clause applying characterized functions is stated by a binder for each
    // application and then its premises (SPEC.md SPECEXPR-006). Its
    // applications become the path's binders and its premises its facts; a
    // clause not so stated stays closed.
    kernel::Proposition open(kernel::Proposition clause, const Applications& applications,
                             const std::vector<kernel::Term>& values, State& s) const {
        const kernel::Proposition* at = &clause;
        for (const auto& applied : applications.applied) {
            const auto* quantified = std::get_if<kernel::Forall>(&at->node);
            if (quantified == nullptr || !(quantified->binder == applied.result))
                return clause;
            at = &*quantified->body;
        }
        for (std::size_t premise = 0; premise < applications.premises; ++premise) {
            const auto* implication = std::get_if<kernel::Implies>(&at->node);
            if (implication == nullptr)
                return clause;
            at = &*implication->conclusion;
        }
        const std::size_t first = s.binders.size();
        for (const auto& applied : applications.applied) {
            s.fresh(applied.result);
            clause = kernel::Proposition{*std::get<kernel::Forall>(clause.node).body};
        }
        for (std::size_t premise = 0; premise < applications.premises; ++premise) {
            const auto& implication = std::get<kernel::Implies>(clause.node);
            s.suppose(*implication.premise);
            clause = kernel::Proposition{*implication.conclusion};
        }
        for (std::size_t index = 0; index < applications.applied.size(); ++index) {
            const auto& applied = applications.applied[index];
            std::vector<kernel::Term> arguments;
            arguments.reserve(applied.arguments.size());
            for (const auto& argument : applied.arguments)
                arguments.push_back(specialize_term(argument, values, applications.applied.size()));
            hold(applied.callee, std::move(arguments), first + index, s);
            s.depend(applied.callee);
        }
        return clause;
    }
    // A characterized function is pure: the value held here equals each held
    // before at equal arguments.
    void hold(std::size_t callee, std::vector<kernel::Term> arguments, std::size_t binder, State& s) const {
        const auto& function = program_.contracts[callee];
        const std::size_t depth = s.binders.size();
        const auto variable = [depth](std::size_t position) {
            return kernel::Term::variable(kernel::parameter_reference(depth, position));
        };
        for (const auto& held : s.held) {
            if (held.callee != callee || held.arguments.size() != arguments.size())
                continue;
            auto equal = kernel::Proposition::equality(function.result, variable(binder), variable(held.binder));
            std::optional<kernel::Proposition> same;
            for (std::size_t position = 0; position < arguments.size(); ++position) {
                const auto earlier =
                    kernel::shift(held.arguments[position], static_cast<std::uint32_t>(depth - held.depth));
                if (earlier == arguments[position])
                    continue;
                auto argument =
                    kernel::Proposition::equality(function.parameters[position], arguments[position], earlier);
                same = same ? kernel::Proposition::conjunction(std::move(*same), std::move(argument))
                            : std::move(argument);
            }
            s.suppose(same ? kernel::Proposition::implication(std::move(*same), std::move(equal)) : std::move(equal));
        }
        s.held.push_back({callee, std::move(arguments), binder, depth});
    }
    std::expected<kernel::Term, Failure> lower(const vir::Expr& expr, const State& s, Guarded guarded = nullptr) const {
        return lower_value(expr, definitions_, s.binders.size(), &s.calls, &s.versions, &s.opaque, guarded);
    }
    bool aggregate(const vir::Expr& expr, State& s) const {
        return bind_assembled(
                   expr, s.calls, [&](const vir::Expr& e) { return lower(e, s); },
                   [&](const vir::Expr& site, const kernel::Type& type, std::vector<kernel::Proposition> facts) {
                       s.calls.emplace(site.id.value, s.binders.size());
                       s.fresh(type);
                       for (auto& f : facts)
                           s.suppose(std::move(f));
                   })
            .has_value();
    }
    bool check_entry(const State& s, const vir::Expr& expr, bool extent) {
        const auto at = [&](const vir::Expr& e) {
            return lower(e, s, &program_.guarded);
        };
        auto type = core_type(expr.type);
        auto value = at(expr);
        auto defined = owed_definedness(expr, at, &program_.guarded, &program_);
        const auto& range = expr.provenance.range;
        if (!type || !type->is_integer() || !value || !defined ||
            (*defined && !claim(s, Origin::DefinedBehavior, range, std::move(**defined))) ||
            !membership(s, expr.type, *value, range))
            return false;
        return !extent ||
               claim(s, Origin::CallPrecondition, range,
                     exact_counts::nonnegative(exact_counts::value(type->integer_type(), std::move(*value))));
    }
    bool membership(const State& state, const vir::Type& type, const kernel::Term& value,
                    const source::SourceRange& range) {
        auto p = contracts::membership(program_, type, value);
        return p && (!*p || claim(state, Origin::RefinementIntroduction, range, std::move(**p)));
    }
    bool lower_all(const std::vector<vir::Expr>& expressions, const State& state,
                   std::vector<kernel::Term>& result) const {
        for (const auto& expr : expressions) {
            auto v = lower(expr, state);
            if (!v)
                return false;
            result.push_back(std::move(*v));
        }
        return true;
    }
    // Independently reconstruct the element-count obligation of each memory
    // capability. The logical presence of a capability is still checked by
    // the bridge and Conditions; this pass checks the numerical comparison.
    bool capability_extents(const vir::Call& call, const vir::Expr& site, const State& state,
                            const vir::Function& callee, const ContractVerification& contract,
                            const std::vector<kernel::Term>& args) {
        if (!callee.contract || !function_.contract)
            return false;
        for (const auto& required : callee.contract->capabilities) {
            const auto position = required.place.root.id;
            if (required.place.root.kind != vir::PlaceRoot::Kind::Parameter || position >= args.size())
                return false;
            const auto& actual = call.arguments[position];
            const auto* address = vir::addressed_local(actual);
            if (address &&
                (required.kind != vir::CapabilityKind::Readable || !state.versions.contains(address->version)))
                return false;
            // VERIFIED-046. Reconstruct the claim on this argument and
            // independently check the literal's sole observation.
            if (const auto* literal = std::get_if<vir::Aggregate>(&actual.node);
                !address && literal && actual.type.representation.kind == source::RepresentationKind::Pointer) {
                if (!required.nullable || !required.extent.empty() || literal->operands.size() != 1 ||
                    !literal->operands.front().type.is_boolean() || position >= contract.parameters.size())
                    return false;
                const auto* bit = std::get_if<vir::IntLiteral>(&literal->operands.front().node);
                if (!bit || bit->value != 1 ||
                    !claim(state, Origin::CallPrecondition, site.provenance.range,
                           kernel::predicate(kernel::Term::project(contract.parameters[position], 0, args[position]),
                                             true)))
                    return false;
                continue;
            }
            const auto* passed = std::get_if<vir::ParameterRef>(&actual.node);
            bool certified = address != nullptr;
            std::optional<kernel::Term> extent;
            std::optional<kernel::Type> extent_type;
            if (const auto* handed = std::get_if<vir::Call>(&actual.node);
                handed && handed->library && handed->arguments.size() == 1) {
                const auto& container = handed->arguments.front();
                if (handed->library->operation == source::LibraryOperation::ViewOf) {
                    passed = std::get_if<vir::ParameterRef>(&container.node);
                    certified = std::holds_alternative<vir::PlaceRef>(container.node);
                } else if (handed->library->operation == source::LibraryOperation::DataOf) {
                    passed = std::get_if<vir::ParameterRef>(&container.node);
                    certified = !passed;
                    auto domain = core_type(container.type);
                    auto value = lower(container, state);
                    if (!domain || !domain->is_value() || !value)
                        return false;
                    const auto& projections = std::get<kernel::ValueType>(domain->node).projections;
                    if (projections.empty())
                        return false;
                    extent_type = projections.front();
                    extent = kernel::Term::project(*domain, 0, std::move(*value));
                }
            } else if (std::holds_alternative<vir::PlaceRef>(actual.node) &&
                       actual.type.representation.kind == source::RepresentationKind::Span)
                certified = true;
            if (!extent && actual.type.representation.kind == source::RepresentationKind::Span) {
                auto domain = core_type(actual.type);
                auto value = lower(actual, state);
                if (!domain || !domain->is_value() || !value)
                    return false;
                const auto& fields = std::get<kernel::ValueType>(domain->node).projections;
                if (fields.empty())
                    return false;
                extent_type = fields.front();
                extent = kernel::Term::project(*domain, 0, std::move(*value));
            }
            if (state.unsafe || (!passed && !certified))
                return false;
            const vir::Capability* held = nullptr;
            if (!certified) {
                held = coverage_values::held_permission(function_, required, passed->parameter);
                if (!held)
                    return false;
            }
            // A span's capability with no count covers the view's own elements.
            if (required.extent.empty() && actual.type.representation.kind == source::RepresentationKind::Span)
                continue;
            if ((!address && !held && !extent) || required.extent.size() > 1 || (held && held->extent.size() > 1))
                return false;
            const auto owe = [&](kernel::Proposition goal, bool callee_scope) {
                if (callee_scope)
                    goal = contracts::specialize(std::move(goal), contract.parameters, args);
                return claim(state, Origin::CallPrecondition, site.provenance.range, std::move(goal));
            };
            const auto count = [&](const vir::Capability& cap, bool callee_scope) -> std::optional<kernel::Term> {
                if (cap.extent.empty())
                    return kernel::Term::literal(kernel::kMathInteger, 1);
                const auto& expr = cap.extent.front();
                const auto type = core_type(expr.type);
                const auto at = [&](const vir::Expr& e) {
                    if (callee_scope)
                        return lower_value(e, definitions_, contract.parameters.size(), nullptr, nullptr, nullptr,
                                           &program_.guarded);
                    return lower(e, state, &program_.guarded);
                };
                auto value = at(expr);
                auto defined = owed_definedness(expr, at, &program_.guarded, &program_);
                if (!type || !type->is_integer() || !value || !defined ||
                    (*defined && !owe(std::move(**defined), callee_scope)))
                    return std::nullopt;
                auto member = contracts::membership(program_, expr.type, *value);
                if (!member || (*member && !owe(std::move(**member), callee_scope)))
                    return std::nullopt;
                return exact_counts::value(type->integer_type(), std::move(*value));
            };
            const auto needed = count(required, true);
            if (!needed)
                return false;
            const auto enough = [&](const kernel::Term& bound) {
                const auto depth = static_cast<std::uint32_t>(contract.parameters.size());
                return owe(exact_counts::at_most(*needed, kernel::shift(bound, depth)), true);
            };
            if (address && !enough(kernel::Term::literal(kernel::kMathInteger, 1)))
                return false;
            if (held && (!held->extent.empty() || !extent)) {
                const auto available = count(*held, false);
                if (!available || !enough(*available))
                    return false;
            }
            if (extent && (!extent_type || !extent_type->is_integer() ||
                           !enough(exact_counts::value(extent_type->integer_type(), std::move(*extent)))))
                return false;
        }
        return true;
    }

    // Both readings of a measure must be defined. Keep that requirement in
    // the same ordered conjunction as the specification's lexicographic test.
    bool descent(const State& state, const source::SourceRange& range, Origin origin,
                 const std::vector<const vir::Expr*>& before, const std::vector<const vir::Expr*>& after,
                 const TermLowerer& at_before, const TermLowerer& at_after, const std::vector<kernel::Type>& parameters,
                 const std::vector<kernel::Term>& arguments) {
        if (before.empty() || before.size() != after.size())
            return false;
        std::vector<kernel::Term> next, here;
        std::vector<kernel::IntType> types;
        std::vector<kernel::Proposition> defined;
        const auto binders = static_cast<std::uint32_t>(parameters.size());
        for (std::size_t i = 0; i < before.size(); ++i) {
            auto a = contracts::measure_domain(*before[i], "measure");
            auto b = contracts::measure_domain(*after[i], "measure");
            auto old = at_before(*before[i]);
            auto now = at_after(*after[i]);
            auto defined_after = definedness_of(*after[i], at_after, &program_.guarded, &program_);
            auto defined_before = definedness_of(*before[i], at_before, &program_.guarded, &program_);
            if (!a || !b || !old || !now || !defined_after || !defined_before)
                return false;
            if (*defined_after)
                defined.push_back(std::move(**defined_after));
            if (*defined_before)
                defined.push_back(kernel::shift(**defined_before, binders));
            const auto earlier = kernel::shift(*old, binders);
            auto after_member = contracts::membership(program_, after[i]->type, *now);
            auto before_member = contracts::membership(program_, before[i]->type, earlier);
            if (!after_member || !before_member)
                return false;
            if (*after_member)
                defined.push_back(std::move(**after_member));
            if (*before_member)
                defined.push_back(std::move(**before_member));
            if (kernel::is_unbounded(*b))
                defined.push_back(exact_counts::nonnegative(*now));
            if (kernel::is_unbounded(*a))
                defined.push_back(exact_counts::nonnegative(earlier));
            // Measures of two domains are compared as the integers they are.
            const bool same = *a == *b;
            next.push_back(same ? std::move(*now) : exact_counts::value(*b, std::move(*now)));
            here.push_back(same ? earlier : exact_counts::value(*a, earlier));
            types.push_back(same ? *a : kernel::kMathInteger);
        }
        auto comparison =
            contracts::defined_and(std::move(defined), contracts::lexicographically_below(next, here, types));
        return claim(state, origin, range, contracts::specialize(std::move(comparison), parameters, arguments));
    }

    bool call_descent(const State& state, const vir::Expr& site, const vir::Function& callee,
                      const ContractVerification& contract, const std::vector<kernel::Term>& args) {
        if (!function_.contract || !callee.contract)
            return false;
        std::vector<const vir::Expr*> before, after;
        for (const auto& measure : function_.contract->measures)
            before.push_back(&measure);
        for (const auto& measure : callee.contract->measures)
            after.push_back(&measure);
        return descent(
            state, site.provenance.range, Origin::CallDescent, before, after,
            [&](const vir::Expr& e) { return lower(e, state, &program_.guarded); },
            [&](const vir::Expr& e) {
                return lower_value(e, definitions_, contract.parameters.size(), nullptr, nullptr, nullptr,
                                   &program_.guarded);
            },
            contract.parameters, args);
    }

    // The state a call at `reached` begins in: what C++ sequences before it, on
    // the arm that makes it.
    std::optional<State> calling(const State& s, const DefinednessSite& reached, const State::Posts& posts) const {
        auto entered = s.entering(reached, posts);
        for (const auto& [guard, taken] : reached.guards) {
            if (!entered)
                return std::nullopt;
            const auto condition = lower(*guard, *entered);
            if (!condition)
                return std::nullopt;
            entered->suppose(kernel::predicate(*condition, taken));
        }
        return entered;
    }

    bool bind_call(const vir::Call& call, const DefinednessSite& reached, State& s, const State::Posts& posts,
                   const std::vector<kernel::Type>& parameters, const kernel::Type& result,
                   std::vector<kernel::Term> args, const std::optional<kernel::Proposition>& post,
                   const ContractVerification* contract) {
        if (parameters.size() != args.size())
            return false;
        const vir::Expr& site = *reached.operation;
        std::map<std::uint32_t, std::size_t> positions;
        for (const auto& effect : call.effects)
            if (!positions.contains(effect.version))
                positions.emplace(effect.version, positions.size());
        const auto count = static_cast<std::uint32_t>(positions.size() + 1);
        for (auto& arg : args)
            arg = kernel::shift(arg, count);
        const auto entry = args;
        const auto first = s.binders.size();
        std::set<std::uint32_t> modified;
        for (const auto& effect : call.effects) {
            if (effect.argument >= args.size() || s.versions.contains(effect.version) ||
                !modified.insert(effect.argument).second)
                return false;
            auto type = core_type(effect.declared);
            if (!type || *type != parameters[effect.argument])
                return false;
            const auto position = positions.at(effect.version);
            auto [existing, inserted] = s.opaque.emplace(effect.version, first + position);
            if (inserted) {
                if (s.binders.size() != first + position)
                    return false;
                s.fresh(*type);
            } else if (existing->second != first + position || existing->second >= s.binders.size() ||
                       s.binders[existing->second] != *type)
                return false;
            args[effect.argument] =
                kernel::Term::variable(kernel::VarIndex{static_cast<std::uint32_t>(positions.size() - position)});
        }
        s.calls.emplace(site.id.value, s.binders.size());
        s.fresh(result);
        auto value = kernel::Term::variable(kernel::VarIndex{0});
        std::optional<kernel::Proposition> established;
        if (contract)
            established =
                open(contracts::postcondition_at(*contract, entry, args, value), contract->postcondition_applications,
                     contracts::state_values(*contract, entry, args, value), s);
        else if (post) {
            auto types = parameters;
            types.push_back(result);
            auto values = args;
            values.push_back(value);
            established = contracts::specialize(*post, types, values);
        }
        if (established) {
            // It holds where the call is made, which each guard decides.
            for (const auto& [guard, taken] : std::views::reverse(reached.guards)) {
                const auto condition = lower(*guard, s);
                if (!condition)
                    return false;
                established =
                    kernel::Proposition::implication(kernel::predicate(*condition, taken), std::move(*established));
            }
            s.suppose(std::move(*established));
        }
        const auto entered = calling(s, reached, posts);
        for (const auto& effect : call.effects)
            if (!entered || !membership(*entered, effect.declared, args[effect.argument], site.provenance.range))
                return false;
        return true;
    }

    bool evaluate(const vir::Expr& expr, State& s) {
        if (!aggregate(expr, s))
            return false;
        std::vector<const vir::Expr*> sites;
        collect_calls(expr, declarations_, sites);
        State::Posts posts;
        for (const auto* site : sites) {
            if (s.calls.contains(site->id.value))
                continue;
            const auto& call = std::get<vir::Call>(site->node);
            std::vector<kernel::Term> args;
            const auto occurrence = site_within(expr, *site);
            if (!occurrence)
                return false;
            const auto& reached = *occurrence;
            const auto entered = calling(s, reached, posts);
            if (!entered || !lower_all(call.arguments, s, args))
                return false;
            if (call.validation) {
                const auto* refinement = program_.refinement(*call.validation);
                if (!refinement || refinement->parameters.size() != 1)
                    return false;
                auto holds = contracts::specialize(refinement->predicate, refinement->parameters,
                                                   {kernel::Term::variable(kernel::VarIndex{1})});
                auto post = kernel::Proposition::implication(
                    kernel::predicate(kernel::Term::variable(kernel::VarIndex{0}), true), std::move(holds));
                if (!bind_call(call, reached, s, posts, refinement->parameters, kernel::Type{kernel::kBoolean}, args,
                               post, nullptr))
                    return false;
                posts.emplace_back(site, s.events.size() - 1);
            } else if (call.library) {
                const auto* summary = program_.library_summary(call.callee.usr);
                if (!summary || summary->parameters.size() != args.size())
                    return false;
                for (const auto& pre : summary->preconditions)
                    if (!claim(*entered, Origin::CallPrecondition, site->provenance.range,
                               contracts::specialize(pre, summary->parameters, args)))
                        return false;
                if (!bind_call(call, reached, s, posts, summary->parameters, summary->result, args,
                               summary->postcondition, nullptr))
                    return false;
                if (summary->postcondition)
                    posts.emplace_back(site, s.events.size() - 1);
            } else {
                auto found = plans_.find(call.callee.usr);
                auto declared = declarations_.find(call.callee.usr);
                if (found == plans_.end() || declared == declarations_.end())
                    return false;
                const auto& callee = program_.contracts[found->second];
                if (callee.parameters.size() != args.size() ||
                    !capability_extents(call, *site, *entered, *declared->second, callee, args))
                    return false;
                for (std::size_t index = 0; index < callee.preconditions.size(); ++index) {
                    auto owed = contracts::specialize(callee.preconditions[index], callee.parameters, args);
                    if (index < callee.precondition_applications.size() &&
                        !callee.precondition_applications[index].applied.empty()) {
                        State applying = *entered;
                        owed = open(std::move(owed), callee.precondition_applications[index], args, applying);
                        if (!claim(applying, Origin::CallPrecondition, site->provenance.range, std::move(owed)))
                            return false;
                        continue;
                    }
                    if (!claim(*entered, Origin::CallPrecondition, site->provenance.range, std::move(owed)))
                        return false;
                }
                const auto recursive = [&](const std::string& symbol) {
                    const auto target = plans_.find(symbol);
                    return target != plans_.end() &&
                           std::ranges::find(plan_.recursion, target->second) != plan_.recursion.end();
                };
                // A dispatched call recurses where any override it may run does,
                // and descends against the measure of the function it names.
                if ((recursive(call.callee.usr) ||
                     std::ranges::any_of(call.dispatch, recursive, &vir::SymbolId::usr)) &&
                    !call_descent(*entered, *site, *declared->second, callee, args))
                    return false;
                const std::size_t before = s.binders.size();
                std::vector<kernel::Term> passed = args;
                if (!bind_call(call, reached, s, posts, callee.parameters, callee.result, args, callee.postcondition,
                               &callee))
                    return false;
                posts.emplace_back(site, s.events.size() - 1);
                if (program_.characterization(call.callee.usr) != nullptr) {
                    for (auto& argument : passed)
                        argument = kernel::shift(argument, static_cast<std::uint32_t>(s.binders.size() - before));
                    hold(found->second, std::move(passed), s.calls.at(site->id.value), s);
                }
                s.depend(found->second);
                for (const auto& target : call.dispatch) {
                    const auto overriding = plans_.find(target.usr);
                    if (overriding == plans_.end())
                        return false;
                    s.depend(overriding->second);
                }
            }
        }
        std::vector<kernel::Proposition> facts;
        for (const auto& site : definedness_sites(expr)) {
            const auto entered = s.entering(site, posts);
            if (!entered)
                return false;
            auto p = definedness_condition(site, [&](const vir::Expr& e) { return lower(e, *entered); });
            if (!p || !claim(*entered, Origin::DefinedBehavior, site.operation->provenance.range, *p))
                return false;
            facts.push_back(std::move(*p));
        }
        for (auto& p : facts)
            s.suppose(std::move(p));
        return true;
    }

    bool returned(const vir::Expr& expr, State& s) {
        if (plan_.entry_values || !evaluate(expr, s))
            return false;
        auto value = lower(expr, s);
        if (!value)
            return false;
        const auto fresh = static_cast<std::uint32_t>(s.binders.size() - plan_.parameters.size());
        auto values = parameter_values(s);
        values.push_back(*value);
        auto owed = open(kernel::instantiate(kernel::shift(plan_.postcondition, fresh, 1), *value),
                         plan_.postcondition_applications, values, s);
        return claim(s, Origin::ReturnPath, expr.provenance.range, std::move(owed));
    }
    bool returned_state(const vir::Expr& expr, const vir::ReturnState& node, State& s) {
        if (node.operands.size() != plan_.parameters.size() + 1 || !evaluate(node.operands.front(), s))
            return false;
        auto value = lower(node.operands.front(), s);
        if (!value)
            return false;
        std::vector<kernel::Term> arguments, entry;
        for (std::size_t i = 0; i < plan_.parameters.size(); ++i) {
            auto argument = lower(node.operands[i + 1], s);
            if (!argument)
                return false;
            arguments.push_back(std::move(*argument));
            entry.push_back(kernel::Term::variable(kernel::parameter_reference(s.binders.size(), i)));
        }
        auto owed = contracts::owed_at_return(plan_, entry, arguments, *value);
        owed = open(std::move(owed), plan_.postcondition_applications,
                    contracts::state_values(plan_, entry, std::move(arguments), std::move(*value)), s);
        return claim(s, Origin::ReturnPath, expr.provenance.range, std::move(owed));
    }
    bool bound(const vir::Expr& expr, const vir::ElementBound& node, State& s) {
        if (node.operands.size() != 2 || node.extent.size() != 1 || !evaluate(node.operands[0], s))
            return false;
        auto index = lower(node.operands[0], s);
        auto type = core_type(node.operands[0].type);
        const auto extent_type = core_type(node.extent.front().type);
        if (!index || !type || !type->is_integer() || !extent_type || !extent_type->is_integer() ||
            !evaluate(node.extent.front(), s))
            return false;
        auto extent = lower(node.extent.front(), s);
        if (!extent)
            return false;
        auto goal = exact_counts::inside(exact_counts::value(type->integer_type(), std::move(*index)),
                                         exact_counts::value(extent_type->integer_type(), std::move(*extent)));
        const auto& range = node.operands[0].provenance.range;
        return claim(s, Origin::ElementBounds, range.begin.is_valid() ? range : expr.provenance.range, std::move(goal));
    }

    // An invariant is a proposition over the path's values, as a law's is.
    std::expected<kernel::Proposition, Failure> stated(const vir::Expr& invariant, std::size_t binders, const State& s,
                                                       const OpaqueBindings& opaque) const {
        return lower_scoped_predicate(invariant, program_, definitions_, plan_.parameters.size(), binders, s.calls,
                                      s.versions, opaque);
    }

    bool enter(const vir::Expr& expr, const vir::Loop& loop, State& s, std::vector<ActiveLoop>& loops) {
        const auto n = loop.heads.size();
        if (n > loop.operands.size() || loop.invariants > loop.operands.size() - n ||
            loop.measures >= loop.operands.size() - n - loop.invariants ||
            loop.operands.size() - n - loop.invariants - loop.measures != 1)
            return false;
        std::vector<kernel::Type> types;
        State entry = s;
        for (std::size_t i = 0; i < n; ++i) {
            auto type = core_type(loop.operands[i].type);
            if (!type || !entry.versions.emplace(loop.heads[i], &loop.operands[i]).second ||
                s.opaque.contains(loop.heads[i]))
                return false;
            types.push_back(*type);
            if (coverage_values::membership_required(loop.operands[i].type)) {
                auto value = lower(loop.operands[i], s);
                if (!value || !membership(s, loop.operands[i].type, *value, expr.provenance.range))
                    return false;
            }
        }
        for (std::size_t i = 0; i < loop.invariants; ++i) {
            const auto& invariant = loop.operands[n + i];
            auto p = stated(invariant, entry.binders.size(), entry, entry.opaque);
            if (!p || !claim(s, Origin::LoopEntry, invariant.provenance.range, *p))
                return false;
        }
        for (std::size_t i = 0; i < n; ++i) {
            s.opaque.emplace(loop.heads[i], s.binders.size());
            s.fresh(types[i]);
        }
        for (std::size_t i = 0; i < n; ++i) {
            auto member = contracts::membership(program_, loop.operands[i].type,
                                                kernel::Term::variable(kernel::parameter_reference(n, i)));
            if (!member)
                return false;
            if (*member)
                s.suppose(std::move(**member));
        }
        for (std::size_t i = 0; i < loop.invariants; ++i) {
            auto p = stated(loop.operands[n + i], s.binders.size(), s, s.opaque);
            if (!p)
                return false;
            s.suppose(std::move(*p));
        }
        // If a loop can pass through an unsafe region, its next iteration
        // cannot rely on a caller capability. Follow the same conservative
        // reachability convention, without invoking Conditions.
        const auto& body = loop.operands.back();
        const auto* branch = std::get_if<vir::Conditional>(&body.node);
        std::vector<const vir::Expr*> todo{branch && branch->operands.size() == 3 ? &branch->operands[1] : &body};
        while (!todo.empty() && !s.unsafe) {
            const auto* e = todo.back();
            todo.pop_back();
            if (std::holds_alternative<vir::UnsafeRegion>(e->node)) {
                s.unsafe = true;
                break;
            }
            std::visit(
                [&](const auto& node) {
                    if constexpr (requires { node.operands; })
                        for (const auto& child : node.operands)
                            todo.push_back(&child);
                },
                e->node);
        }
        loops.push_back({&loop, std::move(types)});
        return true;
    }
    bool iterate(const vir::Expr& expr, const vir::Iterate& node, const State& s,
                 const std::vector<ActiveLoop>& loops) {
        const auto active =
            std::find_if(loops.rbegin(), loops.rend(), [&](const auto& l) { return l.loop->loop == node.loop; });
        if (active == loops.rend())
            return false;
        const auto& loop = *active->loop;
        const auto n = loop.heads.size();
        if (n != node.operands.size())
            return false;
        std::vector<kernel::Term> values;
        if (!lower_all(node.operands, s, values))
            return false;
        for (std::size_t i = 0; i < n; ++i) {
            if (loop.operands[i].type != node.operands[i].type ||
                !membership(s, loop.operands[i].type, values[i], expr.provenance.range))
                return false;
        }
        OpaqueBindings holes = s.opaque;
        for (std::size_t i = 0; i < n; ++i)
            holes[loop.heads[i]] = s.binders.size() + i;
        const auto next = [&](const vir::Expr& e) {
            return lower_value(e, definitions_, s.binders.size() + n, &s.calls, &s.versions, &holes, &program_.guarded);
        };
        for (std::size_t i = 0; i < loop.invariants; ++i) {
            auto invariant = stated(loop.operands[n + i], s.binders.size() + n, s, holes);
            if (!invariant || !claim(s, Origin::LoopPreservation, expr.provenance.range,
                                     contracts::specialize(std::move(*invariant), active->carried, values)))
                return false;
        }
        if (loop.measures) {
            std::vector<const vir::Expr*> measures;
            measures.reserve(loop.measures);
            for (std::size_t i = 0; i < loop.measures; ++i)
                measures.push_back(&loop.operands[n + loop.invariants + i]);
            return descent(
                s, measures.front()->provenance.range, Origin::LoopDescent, measures, measures,
                [&](const vir::Expr& e) { return lower(e, s, &program_.guarded); }, next, active->carried, values);
        }
        return true;
    }
    bool split(const vir::CaseSplit& node, State s, const std::vector<ActiveLoop>& loops,
               std::vector<Pending>& pending) {
        if (node.operands.empty() || node.discriminators > node.operands.size() - 1 ||
            node.arms.size() != node.operands.size() - 1 - node.discriminators || node.arms.empty())
            return false;
        const auto first = 1 + node.discriminators;
        if (node.product) {
            if (node.discriminators || node.arms.size() != 1 || node.arms.front().descriptor)
                return false;
            pending.push_back({&node.operands[first], std::move(s), loops});
            return true;
        }
        std::vector<kernel::Term> discriminators;
        for (std::size_t i = 0; i < node.discriminators; ++i) {
            auto v = lower(node.operands[1 + i], s);
            if (!v)
                return false;
            discriminators.push_back(std::move(*v));
        }
        std::vector<std::optional<std::size_t>> arm_of(node.discriminators);
        std::optional<std::size_t> residual;
        for (std::size_t i = 0; i < node.arms.size(); ++i) {
            if (const auto d = node.arms[i].descriptor) {
                if (*d >= arm_of.size() || arm_of[*d])
                    return false;
                arm_of[*d] = i;
            } else {
                if (!node.residual || residual)
                    return false;
                residual = i;
            }
        }
        if (node.residual != residual.has_value() || (!node.residual && arm_of.empty()))
            return false;
        if (residual) {
            const std::size_t residual_arm = *residual;
            State state = s;
            for (const auto& d : discriminators)
                state.suppose(kernel::predicate(d, false));
            pending.push_back({&node.operands[first + residual_arm], std::move(state), loops});
        }
        for (std::size_t k = arm_of.size(); k > 0; --k) {
            const auto i = k - 1;
            const std::optional<std::size_t> arm = arm_of[i];
            if (!arm)
                return false;
            State state = s;
            for (std::size_t j = 0; j < i; ++j)
                state.suppose(kernel::predicate(discriminators[j], false));
            if (node.residual || i + 1 < arm_of.size())
                state.suppose(kernel::predicate(discriminators[i], true));
            pending.push_back({&node.operands[first + *arm], std::move(state), loops});
        }
        return true;
    }
    bool visit(const vir::Expr& expr, State s, std::vector<ActiveLoop> loops, std::vector<Pending>& pending) {
        const auto descend = [&](const vir::Expr& e) {
            pending.push_back({&e, std::move(s), std::move(loops)});
            return true;
        };
        if (const auto* node = std::get_if<vir::UnknownVersion>(&expr.node)) {
            auto type = core_type(node->value_type);
            if (!type || node->operands.size() != 1 || s.versions.contains(node->version) ||
                !s.opaque.emplace(node->version, s.binders.size()).second)
                return false;
            s.fresh(*type);
            if (node->confined) {
                auto p = contracts::membership(program_, node->value_type, kernel::Term::variable(kernel::VarIndex{0}));
                if (!p)
                    return false;
                if (*p)
                    s.suppose(std::move(**p));
            }
            return descend(node->operands.front());
        }
        if (const auto* node = std::get_if<vir::ReturnState>(&expr.node))
            return returned_state(expr, *node, s);
        if (const auto* node = std::get_if<vir::PlaceVersion>(&expr.node)) {
            if (node->operands.size() != 2 || s.versions.contains(node->version) || s.opaque.contains(node->version) ||
                !evaluate(node->operands[0], s))
                return false;
            auto value = lower(node->operands[0], s);
            if (!value || !membership(s, node->declared, *value, node->operands[0].provenance.range))
                return false;
            s.versions.emplace(node->version, &node->operands[0]);
            return descend(node->operands[1]);
        }
        if (const auto* node = std::get_if<vir::ElementBound>(&expr.node))
            return bound(expr, *node, s) && descend(node->operands[1]);
        if (const auto* node = std::get_if<vir::Conditional>(&expr.node)) {
            if (node->operands.size() != 3 || !evaluate(node->operands[0], s))
                return false;
            auto cond = lower(node->operands[0], s);
            if (!cond)
                return false;
            State other = s;
            other.suppose(kernel::predicate(*cond, false));
            pending.push_back({&node->operands[2], std::move(other), loops});
            s.suppose(kernel::predicate(*cond, true));
            return descend(node->operands[1]);
        }
        if (const auto* node = std::get_if<vir::Loop>(&expr.node))
            return enter(expr, *node, s, loops) && descend(node->operands.back());
        if (const auto* node = std::get_if<vir::Iterate>(&expr.node))
            return iterate(expr, *node, s, loops);
        if (const auto* node = std::get_if<vir::PathContradiction>(&expr.node)) {
            for (const auto& arg : node->operands)
                if (!aggregate(arg, s))
                    return false;
            return claim(s, node->omitted ? Origin::OmittedCase : Origin::ImpossiblePath, expr.provenance.range,
                         kernel::Proposition::falsity());
        }
        if (const auto* node = std::get_if<vir::CaseSplit>(&expr.node))
            return split(*node, std::move(s), loops, pending);
        if (const auto* node = std::get_if<vir::ExceptionalEdge>(&expr.node)) {
            if (node->operands.size() != 2)
                return false;
            pending.push_back({&node->operands[1], s, loops});
            return descend(node->operands[0]);
        }
        if (const auto* node = std::get_if<vir::ExceptionalExit>(&expr.node)) {
            for (const auto& operand : node->operands)
                if (!evaluate(operand, s))
                    return false;
            return true;
        }
        if (const auto* node = std::get_if<vir::UnsafeRegion>(&expr.node)) {
            if (node->operands.size() != 1)
                return false;
            s.unsafe = true;
            return descend(node->operands.front());
        }
        return returned(expr, s);
    }
};
} // namespace cppl::obligations::detail::coverage_partial

namespace cppl::obligations::detail {
inline std::vector<PathCoverageError> partial_proposition_coverage(const vir::Module& module, const Program& program,
                                                                   const DefinitionMap& definitions) {
    std::vector<PathCoverageError> errors;
    for (const auto& contract : program.contracts) {
        if (!contract.partial || contract.abstract || contract.imported)
            continue;
        const auto function = std::ranges::find(module.functions, contract.function, &vir::Function::id);
        if (function == module.functions.end() || !function->returned_value)
            continue;
        auto next = coverage_partial::Auditor(module, *function, contract, program, definitions).run(module);
        for (auto& error : next)
            errors.push_back(std::move(error));
    }
    return errors;
}
} // namespace cppl::obligations::detail
