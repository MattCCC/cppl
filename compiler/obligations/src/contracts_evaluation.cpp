// What evaluating an expression owes on a path: capabilities, definedness,
// and the contracts of the calls it makes.

#include "aggregates.hpp"
#include "contracts_conditions.hpp"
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
#include "cppl/vir/ids.hpp"
#include "cppl/vir/module.hpp"
#include "cppl/vir/place.hpp"
#include "cppl/vir/structure.hpp"
#include "cppl/vir/types.hpp"
#include "definedness.hpp"
#include "exact_counts.hpp"
#include "lowering.hpp"
#include "value_names.hpp"
#include "walks.hpp"

#include <algorithm>
#include <cstddef>
#include <cstdint>
#include <expected>
#include <map>
#include <optional>
#include <ranges>
#include <string>
#include <utility>
#include <variant>
#include <vector>

namespace cppl::obligations::detail {

using contracts::Conditions;
using contracts::membership;
using contracts::postcondition_at;
using contracts::refinement_label;
using contracts::specialize;
using contracts::state_values;

std::expected<void, Failure> Conditions::owe_capabilities(const vir::Call& call, const ContractVerification& callee,
                                                          const std::vector<kernel::Term>& arguments,
                                                          const Scope& scope, const vir::Expr& site) {
    const source::SourceLocation& location = site.provenance.range.begin;
    const auto declared = contracts_.find(call.callee.usr);
    if (declared == contracts_.end()) {
        return fail("'" + call.callee_name + "' has no established contract", location);
    }
    const std::optional<vir::Contract>& stated = declared->second->contract;
    if (!stated.has_value()) {
        return fail("'" + call.callee_name + "' has no established contract", location);
    }
    static const std::vector<vir::Capability> none;
    const std::vector<vir::Capability>& held = function_.contract.has_value() ? function_.contract->capabilities : none;
    for (const vir::Capability& required : stated->capabilities) {
        const std::uint32_t position = required.place.root.id;
        if (required.place.root.kind != vir::PlaceRoot::Kind::Parameter || position >= call.arguments.size() ||
            arguments.size() != call.arguments.size() || !required.place.path.empty() ||
            required.place.root.version != 0 || required.extent.size() > 1 ||
            required.origin != vir::CapabilityOrigin::Contract) {
            return fail("the memory capability '" + vir::describe(required) + "' of '" + call.callee_name +
                            "' does not name one of its parameters",
                        location);
        }
        const std::string kind = vir::describe(required.kind);
        const vir::Expr& actual = call.arguments[position];
        const auto* address = vir::addressed_local(actual);
        // SPEC: VERIFIED-046. A literal pointer argument carries no grant.
        // For a guarded one-object requirement prove the guard inactive
        // using the projection of this very argument. Other requirements
        // of the same call still stand, including strict ones on this slot.
        if (required.nullable && required.extent.empty() && !address &&
            actual.type.representation.kind == source::RepresentationKind::Pointer &&
            std::holds_alternative<vir::Aggregate>(actual.node)) {
            const auto domain = core_type(actual.type);
            if (!domain || !domain->is_value() || *domain != callee.parameters[position])
                return fail("the null argument has no matching pointer domain", location);
            const auto& fields = std::get<kernel::ValueType>(domain->node).projections;
            if (fields.size() != 1 || fields.front() != kernel::Type{kernel::kBoolean})
                return fail("the null argument lacks a Boolean nullness projection", location);
            emit(scope, Origin::CallPrecondition, function_.qualified_name + " -> " + call.callee_name,
                 site.provenance.range,
                 kernel::predicate(kernel::Term::project(*domain, 0, arguments[position]), true));
            continue;
        }
        const auto* passed = std::get_if<vir::ParameterRef>(&actual.node);
        // Storage the caller hands on without holding a stated capability
        // for it: a span of a container it tracks, a live span local, or a
        // container's data pointer. The bridge certified each where the
        // call was lowered -- the container live and its storage at the
        // generation the view was formed at, and apart from any container
        // the same call passes by mutable reference (SPEC.md STDMODEL-016,
        // STDMODEL-017). A data pointer designates as many elements as the
        // container has; a span designates its own extent.
        bool certified = false;
        std::optional<vir::Capability> automatic;
        std::optional<kernel::Term> region;
        if (address) {
            // VERIFIED-037. The bridge established a direct address of
            // a live immutable object. Check its exact binding here.
            const auto binding = scope.locals.find(address->place.root.id);
            const auto& object = std::get<vir::Aggregate>(actual.node).operands.back();
            if (required.kind != vir::CapabilityKind::Readable || binding == scope.locals.end() ||
                binding->second->version != address->version || binding->second->place != address->place ||
                binding->second->declared != object.type)
                return fail("a local address requires the current readable object", location);
            auto& permission = automatic.emplace();
            permission.origin = vir::CapabilityOrigin::Semantics;
            permission.kind = vir::CapabilityKind::Readable;
            permission.place = address->place;
            permission.location = actual.provenance.range.begin;
            certified = true;
        } else if (const auto* handed = std::get_if<vir::Call>(&actual.node);
                   handed != nullptr && handed->library.has_value() && handed->arguments.size() == 1) {
            const vir::Expr& container = handed->arguments.front();
            if (handed->library->operation == source::LibraryOperation::ViewOf) {
                // A qualification conversion preserves a parameter's
                // original grant. Only a tracked local supplies its own.
                passed = std::get_if<vir::ParameterRef>(&container.node);
                certified = std::holds_alternative<vir::PlaceRef>(container.node);
            } else if (handed->library->operation == source::LibraryOperation::DataOf) {
                // A span parameter's data is under the capability the
                // caller holds for that span; a tracked container's is the
                // caller's own.
                passed = std::get_if<vir::ParameterRef>(&container.node);
                certified = passed == nullptr;
                const std::optional<kernel::Type> domain = core_type(container.type);
                auto lowered = lower(container, scope);
                if (!domain || !domain->is_value() || !lowered) {
                    return fail("the length of the container whose data is passed for '" + required.place.spelling +
                                    "' is not a value the formal core represents",
                                location);
                }
                region = kernel::Term::project(*domain, 0, std::move(*lowered));
            }
        } else if (std::holds_alternative<vir::PlaceRef>(actual.node) &&
                   actual.type.representation.kind == source::RepresentationKind::Span) {
            certified = true;
        }
        // A certified view must still establish its actual extent. Merely
        // certifying generation/aliasing does not prove that its range is
        // nonempty or large enough for the callee's requested count.
        if (source::is_sequence_view(actual.type.representation.kind) && !region) {
            const auto domain = core_type(actual.type);
            auto lowered = lower(actual, scope);
            if (!domain || !domain->is_value() || !lowered ||
                std::get<kernel::ValueType>(domain->node).projections.empty() ||
                !std::get<kernel::ValueType>(domain->node).projections.front().is_integer())
                return fail("the actual span extent is not represented", location);
            region = kernel::Term::project(*domain, 0, std::move(*lowered));
        }
        if (passed == nullptr && !certified) {
            return fail("calling '" + call.callee_name + "' requires '" + kind + "' of the pointer passed for '" +
                            required.place.spelling + "', and only a pointer parameter of '" +
                            function_.qualified_name + "' whose contract states that capability can supply it",
                        actual.provenance.range.begin.is_valid() ? actual.provenance.range.begin : location);
        }
        const std::string owed = kind + "(" + (passed != nullptr ? passed->name : vir::describe(actual)) + ")";
        if (scope.unsafe.has_value()) {
            return fail("calling '" + call.callee_name + "' requires '" + owed +
                            "', which no longer holds after the unsafe block at " + scope.unsafe->file + ":" +
                            std::to_string(scope.unsafe->line) + ": what that block did to the storage was not checked",
                        location);
        }
        const vir::Capability* holding = automatic ? &*automatic : nullptr;
        if (!certified) {
            // A capability the caller holds only where its pointer is not null
            // meets only one the callee owes under the same condition: this
            // walk does not know which route tested the pointer (SPEC.md
            // VERIFIED-046).
            const auto found = std::ranges::find_if(held, [&](const vir::Capability& candidate) {
                // Validity of this view is included in either access
                // permission. The converse would read uninitialized values.
                const bool range = required.kind == vir::CapabilityKind::ValidRange &&
                                   source::is_sequence_view(actual.type.representation.kind) &&
                                   (candidate.kind == vir::CapabilityKind::Readable ||
                                    candidate.kind == vir::CapabilityKind::Writable) &&
                                   candidate.extent.empty() && !candidate.nullable;
                return (candidate.kind == required.kind || range) &&
                       candidate.place.root.kind == vir::PlaceRoot::Kind::Parameter &&
                       candidate.place.root.id == passed->parameter && (!candidate.nullable || required.nullable) &&
                       candidate.place.root.version == 0 && candidate.place.path.empty() &&
                       candidate.extent.size() <= 1 && candidate.origin == vir::CapabilityOrigin::Contract;
            });
            const auto local = std::ranges::find_if(function_.memory_uses, [&](const vir::MemoryUse& use) {
                return use.requested.kind == required.kind && use.requested.place.root.id == passed->parameter;
            });
            if (found == held.end() && local == function_.memory_uses.end()) {
                const bool nullable = std::ranges::any_of(held, [&](const vir::Capability& candidate) {
                    return candidate.nullable && candidate.kind == required.kind &&
                           candidate.place.root.kind == vir::PlaceRoot::Kind::Parameter &&
                           candidate.place.root.id == passed->parameter;
                });
                return fail("calling '" + call.callee_name + "' requires '" + owed +
                                "', which is not established: the contract of '" + function_.qualified_name +
                                (nullable ? "' states it only where '" + passed->name +
                                                "' is not null, and this call owes it whatever the pointer is"
                                          : "' states no such capability, and 'p != nullptr' does not imply it"),
                            location);
            }
            holding = found == held.end() ? &local->requested : &*found;
        }
        // A span's capability with no count covers the view's own elements,
        // none for an empty one, and the argument is that same view.
        if (required.extent.empty() && source::is_sequence_view(actual.type.representation.kind))
            continue;
        const auto subject = function_.qualified_name + " -> " + call.callee_name;
        const auto owe = [&](kernel::Proposition goal) {
            emit(scope, Origin::CallPrecondition, subject, site.provenance.range, std::move(goal));
        };
        const auto instantiate_callee = [&](kernel::Proposition goal) {
            return specialize(std::move(goal), callee.parameters, arguments);
        };
        const auto in_callee = [&](const vir::Expr& term) {
            return lower_value(term, definitions_, callee.parameters.size(), nullptr, nullptr, nullptr,
                               &program_.guarded);
        };
        kernel::Term needed = kernel::Term::literal(kernel::kMathInteger, 1);
        if (!required.extent.empty()) {
            const auto& count = required.extent.front();
            const auto type = core_type(count.type);
            if (!type || !type->is_integer())
                return fail("a required extent is not an integer", location);
            auto lowered = in_callee(count);
            auto defined = owed_definedness(count, in_callee, &program_.guarded, &program_);
            if (!lowered || !defined)
                return std::unexpected(!lowered ? lowered.error() : defined.error());
            auto member = membership(program_, count.type, *lowered);
            if (!member)
                return std::unexpected(member.error());
            if (*defined)
                owe(instantiate_callee(std::move(**defined)));
            if (*member)
                owe(instantiate_callee(std::move(**member)));
            needed = exact_counts::value(type->integer_type(), std::move(*lowered));
        }
        // `needed` is in the callee's telescope. Move each available bound
        // beneath it before specializing with the actual caller arguments.
        const auto require_bound = [&](const kernel::Term& available) {
            auto comparison = exact_counts::at_most(
                needed, kernel::shift(available, static_cast<std::uint32_t>(callee.parameters.size())));
            owe(instantiate_callee(std::move(comparison)));
        };
        // A span held with no count holds as many elements as its length, which
        // the region below states.
        if (holding != nullptr && (!holding->extent.empty() || !region)) {
            kernel::Term available = kernel::Term::literal(kernel::kMathInteger, 1);
            if (!holding->extent.empty()) {
                const auto& count = holding->extent.front();
                const auto type = core_type(count.type);
                if (!type || !type->is_integer())
                    return fail("a held extent is not an integer", location);
                const auto in_caller = [&](const vir::Expr& term) {
                    return specification_term(term, scope);
                };
                auto lowered = in_caller(count);
                auto defined = owed_definedness(count, in_caller, &program_.guarded, &program_);
                if (!lowered || !defined)
                    return std::unexpected(!lowered ? lowered.error() : defined.error());
                auto member = membership(program_, count.type, *lowered);
                if (!member)
                    return std::unexpected(member.error());
                if (*defined)
                    owe(std::move(**defined));
                if (*member)
                    owe(std::move(**member));
                available = exact_counts::value(type->integer_type(), std::move(*lowered));
            }
            require_bound(available);
        }
        if (region) {
            const auto* length = std::get_if<kernel::Projection>(&region->node);
            if (!length || !length->domain.is_value())
                return fail("an actual region has no length", location);
            const auto& projections = std::get<kernel::ValueType>(length->domain.node).projections;
            if (projections.empty() || !projections.front().is_integer())
                return fail("an actual region has no integer length", location);
            const kernel::IntType integer = projections.front().integer_type();
            require_bound(exact_counts::value(integer, std::move(*region)));
        } else if (certified && holding == nullptr) {
            // Do not turn a storage certificate without a resolved extent
            // into a certificate for even one element of a possibly empty view.
            return fail("the certified storage has no resolved extent", location);
        }
    }
    return {};
}

std::expected<void, Failure> Conditions::evaluate(const vir::Expr& expression, Scope& scope) {
    if (auto assembled = bind_aggregates(expression, scope); !assembled) {
        return assembled;
    }
    std::vector<Supposed> posts;
    if (auto called = evaluate_calls(expression, scope, posts); !called) {
        return called;
    }
    return owe_definedness(expression, scope, posts);
}

std::expected<void, Failure> Conditions::bind_aggregates(const vir::Expr& expression, Scope& scope) const {
    return bind_assembled(
        expression, scope.calls, [&](const vir::Expr& member) { return lower(member, scope); },
        [&](const vir::Expr& site, const kernel::Type& type, std::vector<kernel::Proposition> facts) {
            scope.calls.emplace(site.id.value, scope.binders.size());
            scope.names.emplace(scope.binders.size(), names::of_aggregate(site));
            scope.binders.push_back(type);
            scope.events.emplace_back(type);
            for (kernel::Proposition& fact : facts) {
                scope.events.emplace_back(std::move(fact));
            }
        });
}

Conditions::Scope Conditions::entering(const Scope& scope, const DefinednessSite& site,
                                       const std::vector<Supposed>& posts) {
    Scope left = scope;
    // A supposed proposition binds nothing, so removing one leaves every
    // binder where it was.
    for (const Supposed& post : std::views::reverse(posts)) {
        if (!sequenced_before(site, *post.call)) {
            left.events.erase(left.events.begin() + static_cast<std::ptrdiff_t>(post.event));
        }
    }
    return left;
}

std::expected<Conditions::Scope, Failure> Conditions::calling(const Scope& scope, const DefinednessSite& site,
                                                              const std::vector<Supposed>& posts) const {
    Scope entered = entering(scope, site, posts);
    for (const auto& [guard, taken] : site.guards) {
        auto condition = lower(*guard, entered);
        if (!condition) {
            return std::unexpected(condition.error());
        }
        entered.events.emplace_back(kernel::predicate(*condition, taken));
    }
    return entered;
}

std::expected<void, Failure> Conditions::owe_definedness(const vir::Expr& expression, Scope& scope,
                                                         const std::vector<Supposed>& posts) {
    std::vector<kernel::Proposition> established;
    for (const DefinednessSite& site : definedness_sites(expression)) {
        const Scope entered = entering(scope, site, posts);
        auto condition = definedness_condition(
            site, [this, &entered](const vir::Expr& term) { return lower(term, entered); }, &program_);
        if (!condition) {
            return std::unexpected(condition.error());
        }
        emit(entered, Origin::DefinedBehavior, function_.qualified_name, site.operation->provenance.range, *condition,
             explain(site));
        established.push_back(std::move(*condition));
    }
    for (kernel::Proposition& condition : established) {
        scope.events.emplace_back(std::move(condition));
    }
    return {};
}

std::expected<void, Failure> Conditions::evaluate_calls(const vir::Expr& expression, Scope& scope,
                                                        std::vector<Supposed>& posts) {
    std::vector<const vir::Expr*> sites;
    collect_calls(expression, contracts_, sites);
    for (const vir::Expr* site : sites) {
        if (scope.calls.contains(site->id.value)) {
            continue;
        }
        const auto& call = std::get<vir::Call>(site->node);
        if (call.formal_membership)
            return fail("a proof-only refinement application cannot be evaluated on a runtime path",
                        site->provenance.range.begin);
        std::vector<kernel::Term> arguments;
        for (const vir::Expr& argument : call.arguments) {
            auto lowered = lower(argument, scope);
            if (!lowered) {
                return std::unexpected(lowered.error());
            }
            arguments.push_back(std::move(*lowered));
        }
        const auto occurrence = site_within(expression, *site);
        if (!occurrence) {
            return fail("call not found in its enclosing expression", site->provenance.range.begin);
        }
        const DefinednessSite& reached = *occurrence;
        const auto on_arm = calling(scope, reached, posts);
        if (!on_arm) {
            return std::unexpected(on_arm.error());
        }
        const Scope& entered = *on_arm;
        // A validation tests its argument against a refinement's predicate
        // at run time (SPEC.md RUNTIMECHECK-018). Nothing proves what it
        // returns: the path supposes, of a fresh result, that a true one
        // means the value tested satisfies the refinement, and that fact is
        // RUNTIME-CHECKED at this site (RUNTIMECHECK-011, RUNTIMECHECK-012).
        // On the path where it is false, nothing is supposed.
        if (call.validation.has_value()) {
            auto tested = validation_test(call, *site);
            if (!tested) {
                return std::unexpected(tested.error());
            }
            if (auto supposed = suppose_call(call, reached, {tested->base}, kernel::Type{kernel::kBoolean},
                                             std::move(arguments), tested->postcondition, scope, posts);
                !supposed) {
                return supposed;
            }
            posts.push_back(Supposed{site, scope.events.size() - 1});
            // Walking both paths to a call visits the same physical site.
            // A second spelling can have identical presumed coordinates.
            const auto& range = site->provenance.range;
            if (std::ranges::none_of(validations, [&](const ValidationSite& known) {
                    return known.offset == range.span.offset && known.location == range.begin &&
                           known.refinement == tested->name && known.predicate == tested->predicate;
                })) {
                validations.push_back(ValidationSite{tested->name, tested->predicate, range.begin, range.span.offset});
            }
            continue;
        }
        // A library operation is evaluated against its trusted summary
        // exactly as a verified call is against its contract: its
        // preconditions are owed here, and its postcondition is supposed of
        // fresh values (SPEC.md STDMODEL-013, STDMODEL-023, RFC 0020 §6).
        if (call.library.has_value()) {
            const LibrarySummary* summary = program_.library_summary(call.callee.usr);
            if (summary == nullptr) {
                return fail("the library operation '" + call.callee_name + "' has no stated summary",
                            site->provenance.range.begin);
            }
            if (call.arguments.size() != summary->parameters.size()) {
                return fail("library call argument count differs from its summary", site->provenance.range.begin);
            }
            for (const auto& precondition : summary->preconditions) {
                emit(entered, Origin::CallPrecondition, function_.qualified_name + " -> " + call.callee_name,
                     site->provenance.range, specialize(precondition, summary->parameters, arguments));
            }
            if (auto supposed = suppose_call(call, reached, summary->parameters, summary->result, std::move(arguments),
                                             summary->postcondition, scope, posts);
                !supposed) {
                return supposed;
            }
            // The summary's postcondition is the last event supposed; an
            // operation that states none leaves only its result's binder.
            if (summary->postcondition.has_value()) {
                posts.push_back(Supposed{site, scope.events.size() - 1});
            }
            continue;
        }
        const auto found = established_.find(call.callee.usr);
        if (found == established_.end() || found->second >= program_.contracts.size()) {
            return fail("'" + call.callee_name + "' has no established contract", site->provenance.range.begin);
        }
        const ContractVerification& callee = program_.contracts[found->second];
        if (callee.abstract && std::ranges::none_of(call.dispatch, [&](const vir::SymbolId& target) {
                const auto implementation = established_.find(target.usr);
                return implementation != established_.end() && implementation->second < program_.contracts.size() &&
                       !program_.contracts[implementation->second].abstract;
            })) {
            return fail("an abstract dispatch has no established concrete target", site->provenance.range.begin);
        }
        if (call.arguments.size() != callee.parameters.size()) {
            return fail("call argument count differs from the contract", site->provenance.range.begin);
        }
        if (auto owed = owe_capabilities(call, callee, arguments, entered, *site); !owed) {
            return owed;
        }
        for (std::size_t index = 0; index < callee.preconditions.size(); ++index) {
            kernel::Proposition owed = specialize(callee.preconditions[index], callee.parameters, arguments);
            // One applying characterized functions is owed of the values the
            // path holds of them (SPEC.md SPECEXPR-006).
            if (index < callee.precondition_applications.size() &&
                !callee.precondition_applications[index].applied.empty()) {
                Scope applying = entered;
                owed = open(std::move(owed), callee.precondition_applications[index], arguments, applying);
                emit(applying, Origin::CallPrecondition, function_.qualified_name + " -> " + call.callee_name,
                     site->provenance.range, std::move(owed), precondition_written(callee, index));
                continue;
            }
            emit(entered, Origin::CallPrecondition, function_.qualified_name + " -> " + call.callee_name,
                 site->provenance.range, std::move(owed), precondition_written(callee, index));
        }
        // A call within the recursion group supposes the callee's contract
        // as the induction hypothesis, which holds only at a smaller
        // measure (SPEC.md TERMINATION-007).
        const bool recursive_dispatch = std::ranges::any_of(call.dispatch, [&](const vir::SymbolId& target) {
            const auto resolved = established_.find(target.usr);
            return resolved != established_.end() &&
                   std::ranges::find(recursion_, resolved->second) != recursion_.end();
        });
        if (std::ranges::find(recursion_, found->second) != recursion_.end() || recursive_dispatch) {
            // The named ranking strictly descends; direct override ranking
            // obligations compose to bound each actual recursive target.
            if (auto descent = descends_at_call(call, callee, arguments, entered, *site); !descent) {
                return descent;
            }
        }
        const std::size_t before = scope.binders.size();
        std::vector<kernel::Term> passed = arguments;
        if (auto supposed = suppose_call(call, reached, callee.parameters, callee.result, std::move(arguments),
                                         callee.postcondition, scope, posts, &callee);
            !supposed) {
            return supposed;
        }
        // The callee's postcondition is the last event supposed.
        posts.push_back(Supposed{site, scope.events.size() - 1});
        // A characterized function is pure, so its result here is its value
        // at these arguments wherever a clause applies it (SPEC.md
        // SPECEXPR-006).
        if (program_.characterization(call.callee.usr) != nullptr) {
            for (kernel::Term& argument : passed) {
                argument = kernel::shift(argument, static_cast<std::uint32_t>(scope.binders.size() - before));
            }
            hold(found->second, std::move(passed), scope.calls.at(site->id.value), scope);
        }
        if (std::ranges::find(scope.relied_on, found->second) == scope.relied_on.end()) {
            scope.relied_on.push_back(found->second);
        }
        // A call dispatched on the object's dynamic type is verified from the
        // callee's contract, which holds of whatever override runs only
        // because each was checked against it: the path relies on each of
        // their contracts too (SPEC.md CONTRACT-014, CLASS-016).
        for (const vir::SymbolId& target : call.dispatch) {
            const auto overriding = established_.find(target.usr);
            if (overriding == established_.end()) {
                return fail("its call to '" + call.callee_name +
                                "' may run an override that has no established contract",
                            site->provenance.range.begin);
            }
            if (std::ranges::find(scope.relied_on, overriding->second) == scope.relied_on.end()) {
                scope.relied_on.push_back(overriding->second);
            }
        }
    }
    return {};
}

std::expected<Conditions::ValidationTest, Failure> Conditions::validation_test(const vir::Call& call,
                                                                               const vir::Expr& site) const {
    const source::SourceLocation& location = site.provenance.range.begin;
    if (!call.validation.has_value()) {
        return fail("a call that is no validation was read as one", location);
    }
    const RefinementPredicate* stated = program_.refinement(*call.validation);
    if (stated == nullptr || stated->parameters.size() != 1) {
        return fail("a validation names a refinement with no resolved predicate over one value", location);
    }
    if (stated->unvalidatable.has_value()) {
        return fail("refinement type '" + stated->name + "' cannot be validated at run time: " + *stated->unvalidatable,
                    location);
    }
    if (call.arguments.size() != 1 || core_type(call.arguments.front().type) != std::optional{stated->parameters[0]}) {
        return fail("a validation of '" + stated->name + "' tests one value of its base type", location);
    }
    if (core_type(site.type) != std::optional{kernel::Type{kernel::kBoolean}}) {
        return fail("a validation of '" + stated->name + "' is a bool", location);
    }
    // Over the parameter and then the result: the parameter is #1, the
    // result #0.
    const kernel::Term value = kernel::Term::variable(kernel::VarIndex{1});
    const kernel::Term result = kernel::Term::variable(kernel::VarIndex{0});
    kernel::Proposition holds = specialize(stated->predicate, stated->parameters, {value});
    return ValidationTest{stated->parameters[0],
                          kernel::Proposition::implication(kernel::predicate(result, true), std::move(holds)),
                          stated->name, stated->statement};
}

std::expected<void, Failure> Conditions::suppose_call(const vir::Call& call, const DefinednessSite& reached,
                                                      const std::vector<kernel::Type>& parameters,
                                                      const kernel::Type& result, std::vector<kernel::Term> arguments,
                                                      const std::optional<kernel::Proposition>& postcondition,
                                                      Scope& scope, const std::vector<Supposed>& posts,
                                                      const ContractVerification* callee) {
    const vir::Expr& site = *reached.operation;
    std::map<std::uint32_t, std::size_t> post_positions;
    for (const auto& effect : call.effects) {
        if (!post_positions.contains(effect.version))
            post_positions.emplace(effect.version, post_positions.size());
    }
    const auto fresh = static_cast<std::uint32_t>(post_positions.size() + 1);
    for (auto& argument : arguments)
        argument = kernel::shift(argument, fresh);
    // Each argument's value before the call, which the callee's `old(...)`
    // reads (SPEC.md 11.4, VERIFIED-031): what a written one held until the
    // call gave it a post-state value below.
    const std::vector<kernel::Term> entry = arguments;
    std::vector<std::uint32_t> effect_arguments;
    const auto first_post = scope.binders.size();
    for (const auto& effect : call.effects) {
        if (effect.argument >= arguments.size() || scope.versions.contains(effect.version) ||
            std::ranges::find(effect_arguments, effect.argument) != effect_arguments.end())
            return fail("malformed call mutation", site.provenance.range.begin);
        const auto type = core_type(effect.declared);
        if (!type || *type != parameters[effect.argument])
            return fail("call mutation type mismatch", site.provenance.range.begin);
        effect_arguments.push_back(effect.argument);
        const auto position = post_positions.at(effect.version);
        if (auto existing = scope.opaque.find(effect.version); existing != scope.opaque.end()) {
            if (existing->second != first_post + position || scope.binders[existing->second] != *type)
                return fail("malformed shared call mutation", site.provenance.range.begin);
        } else {
            scope.opaque.emplace(effect.version, scope.binders.size());
            scope.names.emplace(scope.binders.size(), names::after_call(call, effect.argument));
            scope.binders.push_back(*type);
            scope.events.emplace_back(*type);
        }
        arguments[effect.argument] =
            kernel::Term::variable(kernel::VarIndex{static_cast<std::uint32_t>(post_positions.size() - position)});
    }
    scope.calls.emplace(site.id.value, scope.binders.size());
    scope.names.emplace(scope.binders.size(), names::of_call(call));
    scope.binders.push_back(result);
    scope.events.emplace_back(result);
    std::optional<kernel::Proposition> established;
    if (callee != nullptr) {
        // A postcondition applying characterized functions is supposed of the
        // values the path holds of them (SPEC.md SPECEXPR-006).
        const kernel::Term value = kernel::Term::variable(kernel::VarIndex{0});
        established = open(postcondition_at(*callee, entry, arguments, value), callee->postcondition_applications,
                           state_values(*callee, entry, arguments, value), scope);
    } else if (postcondition.has_value()) {
        std::vector<kernel::Type> binders = parameters;
        binders.push_back(result);
        std::vector<kernel::Term> instantiated = arguments;
        instantiated.push_back(kernel::Term::variable(kernel::VarIndex{0}));
        established = specialize(*postcondition, binders, instantiated);
    }
    if (established.has_value()) {
        // A call C++ does not make establishes nothing.
        for (const auto& [guard, taken] : std::views::reverse(reached.guards)) {
            auto condition = lower(*guard, scope);
            if (!condition) {
                return std::unexpected(condition.error());
            }
            established =
                kernel::Proposition::implication(kernel::predicate(*condition, taken), std::move(*established));
        }
        scope.events.emplace_back(std::move(*established));
    }
    for (const auto& effect : call.effects) {
        const auto required = membership(program_, effect.declared, arguments[effect.argument]);
        if (!required)
            return std::unexpected(required.error());
        if (*required) {
            const auto left = calling(scope, reached, posts);
            if (!left) {
                return std::unexpected(left.error());
            }
            emit(*left, Origin::RefinementIntroduction,
                 function_.qualified_name + " -> " + refinement_label(effect.declared), site.provenance.range,
                 **required);
        }
    }
    return {};
}

} // namespace cppl::obligations::detail
