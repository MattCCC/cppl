#include "access.hpp"
#include "aggregate_values.hpp"
#include "cppl/clang/ast.hpp"
#include "cppl/source/location.hpp"
#include "cppl/source/representation.hpp"
#include "lowering.hpp"
#include "nested_effects.hpp"
#include "places.hpp"
#include "sum_types.hpp"

#include <clang-c/Index.h>
#include <cstddef>
#include <cstdint>
#include <expected>
#include <optional>
#include <string>
#include <utility>
#include <variant>
#include <vector>

// Writes of the payload a std::optional, a std::variant or a std::expected
// holds, or of a member or an element of it: `*o = e`, `o->m += e`,
// `std::get<i>(v)[0]++` (SPEC.md STDMODEL-003 to STDMODEL-005, 12.10).
//
// A payload is no place of its own. Its holder is one place, and a write of its
// payload is the one write of that place: the value it leaves is the value it
// held, in the same state, with the payload written in it, which the library
// summary `Store` states and which owes the payload's state as reading it does
// (TRUST.md TCB-LIB-012, TCB-LIB-014). A member is written by storing the
// payload it is a member of, every other member of it as it was. So a fact about
// the payload held before describes no version after, and no second write path
// exists for a payload to be written by.
namespace cppl::clangbridge::detail {

using bridge::children_of;
using bridge::presumed_location;
using bridge::same_modeled_value;

namespace {

// `whole` with the member at `path`, from `step` on, holding `value`. Nothing
// where a step selects no member this implementation states.
std::optional<Expr> with_member(const Expr& whole, const std::vector<PlaceStep>& path, std::size_t step,
                                const Expr& value) {
    if (step == path.size()) {
        return value;
    }
    if (!aggregates::structural(whole.type) || path[step].index >= whole.type.projections.size()) {
        return std::nullopt;
    }
    Aggregate members;
    for (std::uint32_t index = 0; index < whole.type.projections.size(); ++index) {
        std::optional<Expr> member = aggregates::member_at(whole, {PlaceStep{path[step].kind, index, 0}});
        if (member.has_value() && index == path[step].index) {
            member = with_member(*member, path, step + 1, value);
        }
        if (!member.has_value()) {
            return std::nullopt;
        }
        members.operands.push_back(std::move(*member));
    }
    Expr written;
    written.type = whole.type;
    written.location = whole.location;
    written.node = std::move(members);
    return written;
}

// The payload `target` names, as a diagnostic names it.
std::string payload_name(const PayloadAccess& target) {
    return "the payload of '" + target.call.type.spelling + "'";
}

// The type of the member of a value of `payload` at `path`, or why a write of it
// alone is not modeled: a refinement of an object the member is part of would be
// owed of the whole object the write leaves.
std::expected<Type, std::string> written_member(const Type& payload, const std::vector<PlaceStep>& path) {
    Type member = payload;
    for (const PlaceStep& step : path) {
        if (!member.refinements.empty()) {
            return std::unexpected("a member of '" + member.spelling +
                                   "', which states a refinement of the whole object, is written in a payload, which "
                                   "is not modeled; assign the whole payload");
        }
        if (!aggregates::structural(member) || step.index >= member.projections.size()) {
            return std::unexpected("this member of a payload of type '" + payload.spelling +
                                   "' is not one this body models");
        }
        Type inner = member.projections[step.index];
        member = std::move(inner);
    }
    return member;
}

} // namespace

// The value `statement` gives the payload, evaluated before its target as C++17
// sequences an assignment's operands ([expr.ass], [over.match.oper]).
std::optional<Expr> BodyLowering::assign_payload(const PayloadAccess& target, CXCursor statement, CXCursor given,
                                                 const Locals& locals, const AfterWrite& rest) {
    return assignment_operand(given, locals, [&](const Locals& after, Expr value) {
        return write_payload(target, statement, std::move(value), after, rest);
    });
}

// Writes `value`, read in the state `before`, to the payload `target` names. It
// is bound once, at the type of what it is written to, whose refinement it owes
// there, and a member's payload is read once, at the version its holder has
// after the value was evaluated.
std::optional<Expr> BodyLowering::write_payload(const PayloadAccess& target, CXCursor statement, Expr value,
                                                const Locals& before, const AfterWrite& rest) {
    if (const auto* refused = std::get_if<Unsupported>(&value.node)) {
        return reject(refused->reason);
    }
    Locals state = before;
    if (!begin_unordered(target.call.object, clang_getNullCursor(), state)) {
        return std::nullopt;
    }
    const std::optional<std::size_t> object = updated_local(target.call.object, state);
    if (!object) {
        return std::nullopt;
    }
    Expr payload = payload_held(
        target, read_place(state, state[*object].referent.value_or(*object), target.call.object), statement);
    if (const auto* refused = std::get_if<Unsupported>(&payload.node)) {
        return reject(refused->reason);
    }
    if (!end_unordered(state)) {
        return std::nullopt;
    }
    const std::expected<Type, std::string> written = written_member(payload.type, target.path);
    if (!written) {
        return reject(written.error());
    }
    if (!same_modeled_value(*written, value.type)) {
        return reject("assigning '" + value.type.spelling + "' to " + payload_name(target) + " of type '" +
                      written->spelling + "' is a conversion that is not modeled");
    }
    const std::uint32_t version = next_version++;
    const Place place = anonymous_place("the value written to " + payload_name(target));
    Expr given;
    given.type = *written;
    given.location = value.location;
    given.node = PlaceRef{version, place};
    const Branch after = [&](const Locals& assigned) {
        return rest(assigned, given);
    };
    std::optional<Expr> body;
    if (target.path.empty()) {
        body = store_payload(target, *object, given, statement, state, after);
    } else {
        const std::uint32_t held = next_version++;
        const Place kept = anonymous_place(payload_name(target));
        Expr read;
        read.type = payload.type;
        read.location = payload.location;
        read.node = PlaceRef{held, kept};
        std::optional<Expr> whole = with_member(read, target.path, 0, given);
        if (!whole) {
            return reject("this member of " + payload_name(target) + " is not one this body can state");
        }
        body = store_payload(target, *object, std::move(*whole), statement, state, after);
        if (body) {
            body = bind(held, kept, std::move(payload), std::move(*body), statement);
        }
    }
    if (!body) {
        return std::nullopt;
    }
    return bind(version, place, std::move(value), std::move(*body), statement, *written);
}

// `*o += e`, `++o->m` and their kin: the payload is read once, the update
// computed from it as from any place (writes.cpp), and its result written.
std::optional<Expr> BodyLowering::update_payload(const PayloadAccess& target, CXCursor statement, const Locals& locals,
                                                 const AfterWrite& rest) {
    const std::optional<BinaryOp> op = update_operation(statement);
    if (!op) {
        return std::nullopt;
    }
    Locals state = locals;
    if (!begin_unordered(statement, clang_getNullCursor(), state)) {
        return std::nullopt;
    }
    const std::optional<std::size_t> object = updated_local(target.call.object, state);
    if (!object) {
        return std::nullopt;
    }
    Expr payload = payload_held(
        target, read_place(state, state[*object].referent.value_or(*object), target.call.object), statement);
    if (const auto* refused = std::get_if<Unsupported>(&payload.node)) {
        return reject(refused->reason);
    }
    const std::expected<Type, std::string> written = written_member(payload.type, target.path);
    if (!written) {
        return reject(written.error());
    }
    const std::uint32_t held = next_version++;
    const Place kept = anonymous_place(payload_name(target));
    Expr read;
    read.type = payload.type;
    read.location = payload.location;
    read.node = PlaceRef{held, kept};
    const std::optional<Expr> previous = aggregates::member_at(read, target.path);
    if (!previous) {
        return reject("this member of " + payload_name(target) + " is not one this body can state");
    }
    std::optional<Expr> value = updated_value(statement, *op, *written, payload_name(target), *previous, state);
    if (!value || !end_unordered(state)) {
        return std::nullopt;
    }
    const std::uint32_t version = next_version++;
    const Place place = anonymous_place("the value written to " + payload_name(target));
    Expr given;
    given.type = *written;
    given.location = value->location;
    given.node = PlaceRef{version, place};
    std::optional<Expr> whole = with_member(read, target.path, 0, given);
    if (!whole) {
        return reject("this member of " + payload_name(target) + " is not one this body can state");
    }
    std::optional<Expr> body =
        store_payload(target, *object, std::move(*whole), statement, state, [&](const Locals& assigned) {
            return rest(assigned, effect_of(statement) == Effect::Postfix ? *previous : given);
        });
    if (!body) {
        return std::nullopt;
    }
    body = bind(version, place, std::move(*value), std::move(*body), statement, *written);
    return bind(held, kept, std::move(payload), std::move(*body), statement);
}

// The one write a write of `target`'s payload is: the holder at `object` takes
// the value it held with `payload` for its payload, then `rest`.
std::optional<Expr> BodyLowering::store_payload(const PayloadAccess& target, std::size_t object, Expr payload,
                                                CXCursor statement, const Locals& state, const Branch& rest) {
    Expr stored = payload_stored(target, read_place(state, state[object].referent.value_or(object), target.call.object),
                                 std::move(payload), statement);
    if (const auto* refused = std::get_if<Unsupported>(&stored.node)) {
        return reject(refused->reason);
    }
    library_models.insert(target.call.type.representation.kind);
    // That `operator[]` of a `std::array` designates element `i`, and what
    // `std::get` designates of a pair or a tuple, are what their models trust
    // (TRUST.md TCB-LIB-007).
    Type reached = target.call.type.projections[target.projection];
    for (const PlaceStep& step : target.path) {
        if (reached.representation.kind == source::RepresentationKind::StdArray ||
            source::is_product(reached.representation.kind)) {
            library_models.insert(reached.representation.kind);
        }
        Type inner = reached.projections[step.index];
        reached = std::move(inner);
    }
    return write_then(object, std::move(stored), statement, state,
                      [&](const Locals& assigned) { return owing_in_turn(state, assigned, statement, rest); });
}

} // namespace cppl::clangbridge::detail
