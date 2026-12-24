#include "access.hpp"
#include "aggregate_values.hpp"
#include "constructors.hpp"
#include "continuation.hpp"
#include "conversions.hpp"
#include "cppl/clang/ast.hpp"
#include "default_arguments.hpp"
#include "expressions.hpp"
#include "lowering.hpp"
#include "places.hpp"
#include "signature.hpp"
#include "statements.hpp"
#include "symbols.hpp"
#include "types.hpp"

#include <algorithm>
#include <clang-c/Index.h>
#include <cstddef>
#include <cstdint>
#include <optional>
#include <ranges>
#include <string>
#include <utility>
#include <variant>
#include <vector>

namespace cppl::clangbridge::detail {

using bridge::presumed_location;
using bridge::record_fields;
using bridge::take;

// Every constructor call on enclosing storage uses the ordinary verified-call
// protocol. Old receiver slots are storage placeholders (not reads), the
// target's CallEffects provide new versions, and the continuation begins
// only on normal return. Bind each initialization flag after the call so
// the existing read and return checks see exactly the lifetime transition.
std::optional<Expr> BodyLowering::lower_subobject_construction(const ConstructionStep& step, const Locals& locals,
                                                               const Branch& rest) {
    if (!signature.receiver || !step.subobject_call)
        return reject("a subobject construction step has no resolved receiver");
    // A call no expression makes stands where its subobject is declared.
    const SubobjectCall& made = *step.subobject_call;
    const Receiver& receiver = *signature.receiver;
    const auto construction = clang_Cursor_isNull(made.construction) != 0 ? step.at : made.construction;
    return forming(construction, [&] { return construct_subobject(step, made, receiver, locals, rest); });
}

std::optional<Expr> BodyLowering::construct_subobject(const ConstructionStep& step, const SubobjectCall& made,
                                                      const Receiver& receiver, const Locals& locals,
                                                      const Branch& rest) {
    const bool implicit = clang_Cursor_isNull(made.construction) != 0;
    const auto construction = implicit ? step.at : made.construction;
    const auto target = made.constructor;
    Call call;
    call.callee_usr = symbol_of(target);
    call.callee_name = qualified_name_of(target);
    if (call.callee_usr.empty())
        return reject("a subobject constructor has no resolved symbol");
    // The arguments are read before the call, in the state it is made in.
    Locals after = locals;
    std::vector<Expr> passed;
    if (!begin_unordered(construction, construction, after, Parts::Operands))
        return std::nullopt;
    const int count = clang_Cursor_getNumArguments(implicit ? target : construction);
    if (count < 0 || count != clang_Cursor_getNumArguments(target))
        return reject("a subobject constructor's arguments differ from the resolved declaration");
    for (int i = 0; i < count; ++i) {
        const auto argument = clang_Cursor_getArgument(implicit ? target : construction, static_cast<unsigned>(i));
        auto value =
            implicit || is_default_argument(argument)
                ? lower_default_argument(construction, target, static_cast<unsigned>(i), argument, signature, after, 0)
                : runtime_value(build_expression(argument, signature, after, 0, false), signature.clause);
        if (const auto* unsupported = std::get_if<Unsupported>(&value.node))
            return reject("an unmodeled subobject constructor argument: " + unsupported->reason);
        passed.push_back(std::move(value));
    }
    if (!end_unordered(after))
        return std::nullopt;
    const std::vector<std::uint32_t> made_at = after.versions();
    std::vector<std::size_t> flags;
    std::vector<std::size_t> entries;
    for (const auto& [leaf, ready] : step.receiver_embedding) {
        if (leaf >= receiver.leaves.size())
            return reject("a subobject constructor names an invalid receiver leaf");
        const auto entry = find_local(after, receiver.record, receiver.leaves[leaf].path);
        if (!entry || *entry >= after.size() || std::ranges::contains(entries, *entry))
            return reject("a subobject constructor does not name unique uninitialized storage");
        auto& member = after[*entry];
        if (member.assigned || member.destroyed || !member.initialization)
            return reject("a subobject constructor does not name unique uninitialized storage");
        const auto flag = *member.initialization;
        entries.push_back(*entry);
        if (flag >= after.size() || !after[flag].tracks_initialization || std::ranges::contains(flags, flag))
            return reject("a subobject constructor has an invalid initialization flag");
        Expr place;
        place.type = member.type;
        place.location = presumed_location(clang_getCursorLocation(construction));
        place.node = PlaceRef{member.version, place_of(after, *entry)};
        call.arguments.push_back(std::move(place));
        const auto version = next_version++;
        call.effects.push_back(CallEffect{static_cast<std::uint32_t>(call.arguments.size() - 1), version, member.type});
        member.version = version;
        member.assigned = ready;
        member.left_by_constructor = !ready;
        if (ready) {
            valid_versions.insert(version);
            after[flag].version = next_version++;
            flags.push_back(flag);
        } else {
            member.refinement_owed.reset();
        }
    }
    // What the target wrote may be what a reference parameter designates.
    std::vector<std::size_t> reached;
    for (const std::size_t entry : entries) {
        for (const std::size_t changed : invalidate_aliases(entry, after)) {
            if (!std::ranges::contains(reached, changed))
                reached.push_back(changed);
        }
    }
    for (Expr& argument : passed)
        call.arguments.push_back(std::move(argument));
    // Unsafe code the constructor runs may keep the address of what it is
    // handed, and change what it reaches beside its own subobject.
    Locals changed_by = after;
    if (!implicit)
        keep_handed(construction, changed_by);
    if (!run_unsafely(construction, target, changed_by, made_at))
        return std::nullopt;
    auto body = owing_objects(changed_by, construction, rest);
    if (!body)
        return std::nullopt;
    for (const auto flag : std::ranges::reverse_view(flags))
        body = bind(after[flag].version, place_of(after, flag), boolean_literal(true, construction), std::move(*body),
                    construction, boolean_type());
    for (const auto changed : reached)
        body = unknown(after, changed, std::move(*body), construction);
    Expr value;
    value.type = convert_type(clang_getCursorResultType(target));
    value.location = presumed_location(clang_getCursorLocation(construction));
    value.node = std::move(call);
    return bind(next_version++, anonymous_place("subobject construction"), std::move(value), std::move(*body),
                construction);
}

// A member of class type initialized from another object of its type, or from a
// call's result: the value is evaluated once, and each of the member's places
// takes its member of it (SPEC.md CLASS-004, TRUST.md TCB-AGGREGATE-001).
std::optional<Expr> BodyLowering::lower_whole_member(const ConstructionStep& member, const Locals& locals,
                                                     const Branch& rest) {
    if (!signature.receiver.has_value()) {
        return reject("a constructor's implicit object is not one this implementation models");
    }
    const Receiver& receiver = *signature.receiver;
    std::vector<std::size_t> places;
    for (const std::size_t leaf : member.whole) {
        const std::optional<std::size_t> place = leaf < receiver.leaves.size()
                                                     ? find_local(locals, receiver.record, receiver.leaves[leaf].path)
                                                     : std::nullopt;
        if (!place.has_value()) {
            return reject("a member's place is not tracked where its constructor initializes it");
        }
        places.push_back(*place);
    }
    const std::vector<CXCursor> fields = record_fields(clang_getCanonicalType(clang_getCursorType(receiver.record)));
    const std::uint32_t index = receiver.leaves[member.whole.front()].path.front().index;
    if (index >= fields.size()) {
        return reject("a member's place names no member of its object");
    }
    const CXCursor field = fields[index];
    StructHooks hooks(*this);
    return aggregates::lower_member_initialization(
        hooks, "this->" + take(clang_getCursorSpelling(field)), convert_type(clang_getCursorType(field)), places, 1,
        member.written, member.at, locals,
        [&](const Locals& initialized) { return owing_objects(initialized, member.at, rest); });
}

// Each initialization the plan makes, from `step` on, then the body, each where
// an exception leaving it destroys what was constructed before it.
std::optional<Expr> BodyLowering::lower_construction(const ConstructionPlan& plan, std::size_t step,
                                                     const Continuation& body, const Locals& locals) {
    if (plan.delegation && (plan.steps.size() != 1 || !plan.steps.front().subobject_call || step > 1))
        return reject("malformed delegating construction plan");
    if (step == 0 && !plan.delegation) {
        if (std::optional<std::string> refused = default_initialized_member(plan, locals)) {
            return reject(std::move(*refused));
        }
    }
    Unwinding enclosing = std::exchange(unwinding, unwinding_at(plan, step));
    std::optional<Expr> lowered = step == plan.steps.size() ? lower_statements(body, locals, 0)
                                                            : lower_construction_step(plan, step, body, locals);
    unwinding = std::move(enclosing);
    return lowered;
}

// The initialization at `step`, together with the exception it may end by
// where this body goes on from one: what the object holds already constructed,
// or a parameter, is destroyed, and a handler may catch it (unwinding.cpp).
// Where the exception may find a part of what the step itself initializes
// constructed, no continuation models it and its sites stay exposed.
std::optional<Expr> BodyLowering::lower_construction_step(const ConstructionPlan& plan, std::size_t step,
                                                          const Continuation& body, const Locals& locals) {
    const ConstructionStep& initialization = plan.steps[step];
    expose_initializer(initialization, body, locals);
    const auto initialize = [&](const Branch& rest) {
        return lower_initialization(plan, step, locals, rest);
    };
    std::vector<Function::ExposedCall> sites;
    if (!initialization.partial && excepting(body, locals)) {
        sites = initializer_sites(initialization);
    }
    if (sites.empty()) {
        return initialize([&](const Locals& state) { return lower_construction(plan, step + 1, body, state); });
    }
    const Continuation initialized; // where the step completes; nothing is lowered from it
    return lower_excepting(
        initialization.at, body, locals, sites, 0,
        [&] {
            return initialize([&](const Locals& state) {
                Paused paused;
                observe(&initialized, state, paused);
                return lower_construction(plan, step + 1, body, state);
            });
        },
        &initialized);
}

// The initialization at `step` of `plan` alone, then `rest`. What an
// initializer evaluates is a full-expression of its own, so the side effects
// inside it and the bounds of the elements it selects come before the member
// takes its value.
std::optional<Expr> BodyLowering::lower_initialization(const ConstructionPlan& plan, std::size_t step,
                                                       const Locals& locals, const Branch& rest) {
    const ConstructionStep& initialization = plan.steps[step];
    // The arguments of a pair or a tuple, which its constructor reads once all
    // of them are evaluated, are read up to its last (`initial_value`).
    const bool beside = clang_Cursor_isNull(initialization.beside) == 0;
    if (locals.unordered.has_value() && !beside)
        return once_ordered(locals, [&](const Locals& ended) { return lower_initialization(plan, step, ended, rest); });
    if (initialization.subobject_call)
        return lower_subobject_construction(initialization, locals, rest);
    const Branch initialize = [&](const Locals& state) {
        return lower_initial_value(plan, step, state, rest);
    };
    if (clang_Cursor_isNull(initialization.written) != 0)
        return initialize(locals);
    return forming(initialization.written, [&]() -> std::optional<Expr> {
        Locals state = locals;
        if (beside && !begin_unordered(initialization.beside, clang_getNullCursor(), state, Parts::Operands))
            return std::nullopt;
        return lower_initializer_effects(initialization, state, initialize);
    });
}

// The places the initialization at `step` of `plan` gives a value, each taking
// it, then `rest`.
std::optional<Expr> BodyLowering::lower_initial_value(const ConstructionPlan& plan, std::size_t step,
                                                      const Locals& locals, const Branch& rest) {
    const ConstructionStep& initialization = plan.steps[step];
    if (!initialization.whole.empty())
        return lower_whole_member(initialization, locals, rest);
    if (!signature.receiver.has_value()) {
        return reject("a constructor's implicit object is not one this implementation models");
    }
    const ReceiverLeaf& leaf = signature.receiver->leaves[initialization.leaf];
    const std::optional<std::size_t> local = find_local(locals, signature.receiver->record, leaf.path);
    if (!local.has_value()) {
        return reject("the implicit object's '" + leaf.spelling +
                      "' is not tracked where its constructor initializes it");
    }
    Locals state = locals;
    Expr value;
    if (initialization.constant.has_value()) {
        value = scalar_constant(leaf.type, *initialization.constant, initialization.at);
    } else {
        std::vector<std::size_t> invalidated;
        std::optional<Expr> evaluated = evaluate(initialization.written, state, invalidated);
        if (!evaluated) {
            return std::nullopt;
        }
        if (!invalidated.empty()) {
            return reject("the mem-initializer of '" + leaf.spelling +
                          "' makes a call with uncertain aliases, which is not modeled there");
        }
        if (!initialization.selected.empty() && !std::holds_alternative<Unsupported>(evaluated->node)) {
            evaluated = aggregates::member_at(std::move(*evaluated), initialization.selected);
            if (!evaluated)
                return reject("'" + leaf.spelling + "' is not a member of the value initializing it this " +
                              "implementation can state");
        }
        if (!std::holds_alternative<Unsupported>(evaluated->node) && !same_modeled_value(leaf.type, evaluated->type)) {
            const std::string given = evaluated->type.spelling;
            if (scalar_type(leaf.type)) {
                evaluated = scalar_conversion(std::move(*evaluated), leaf.type, initialization.written);
            }
            if (!evaluated || (!std::holds_alternative<Unsupported>(evaluated->node) &&
                               !same_modeled_value(leaf.type, evaluated->type)))
                return reject("initializing '" + leaf.spelling + "' of type '" + leaf.type.spelling + "' from '" +
                              given + "' is a conversion that is not modeled");
        }
        value = std::move(*evaluated);
    }
    // The last initialization of a member completes it, and a member whose
    // type states a refinement of the whole owes it there (refined_objects.cpp).
    const bool completes =
        step + 1 == plan.steps.size() || clang_equalCursors(plan.steps[step + 1].at, initialization.at) == 0;
    return write_then(*local, std::move(value), initialization.at, state, [&](const Locals& written) {
        return completes ? owing_objects(written, initialization.at, rest) : rest(written);
    });
}

} // namespace cppl::clangbridge::detail
