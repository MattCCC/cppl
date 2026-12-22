#include "cppl/clang/ast.hpp"
#include "cppl/clang/resource_program.hpp"
#include "cppl/kernel/types.hpp"
#include "cppl/resource/program.hpp"
#include "cppl/resource/state.hpp"
#include "places.hpp"
#include "resource_lowering.hpp"

#include <algorithm>
#include <clang-c/Index.h>
#include <cstddef>
#include <cstdint>
#include <expected>
#include <optional>
#include <string>
#include <string_view>
#include <utility>
#include <vector>

// Null tests, and where routes on which dynamic objects exist meet (SPEC.md
// MEM-050, MEM-055, MEM-056).
//
// A test of a pointer against the null pointer is a `TestNull` whose routes
// may hold different states: on the one where the pointer is not null its
// guarded objects open, a non-throwing allocation's object beginning first;
// on the other they do not exist, and every pointer designating one is null.
// A condition lowers to routes, each with the state it is in; lowering it
// leaves the state the path was in as it was, so a route that no test made
// differ is in that state. Where routes meet, the objects no scope ends are
// the same on every route, or the body is refused; a pointer that is null or
// designates nothing live on every route designates nothing live there.
namespace cppl::clangbridge::detail {

using bridge::children_of;

namespace {

constexpr std::string_view kDynamic = "MEM-056";

std::vector<CXCursor> operands_of(CXCursor expression) {
    std::vector<CXCursor> found;
    for (const CXCursor child : children_of(expression)) {
        if (clang_isExpression(clang_getCursorKind(child)) != 0) {
            found.push_back(child);
        }
    }
    return found;
}

bool pointer_typed(CXCursor expression) {
    return clang_getCanonicalType(clang_getCursorType(expression)).kind == CXType_Pointer;
}

// `nullptr`, through parentheses and its conversion to a pointer.
bool null_constant(CXCursor expression) {
    CXCursor inner = expression;
    for (unsigned depth = 0; depth < 8; ++depth) {
        const CXCursorKind kind = clang_getCursorKind(inner);
        if (kind == CXCursor_CXXNullPtrLiteralExpr) {
            return true;
        }
        const std::vector<CXCursor> operands = operands_of(inner);
        if ((kind != CXCursor_ParenExpr && kind != CXCursor_UnexposedExpr) || operands.size() != 1) {
            return false;
        }
        inner = operands.front();
    }
    return false;
}

} // namespace

// ---------------------------------------------------------------------------
// Null tests.

// A condition that tests a pointer against the null pointer: the pointer
// converted to `bool`, or `==` or `!=` between it and `nullptr` in either
// order. Nothing where `expression` is no such test (MEM-056).
ResourceLowering::Lowered<std::optional<ResourceLowering::Routes>> ResourceLowering::null_test(CXCursor expression,
                                                                                               unsigned depth) {
    const CXCursorKind kind = clang_getCursorKind(expression);
    const std::vector<CXCursor> operands = operands_of(expression);
    std::optional<CXCursor> tested;
    bool null_when_true = false;
    if (kind == CXCursor_UnexposedExpr && operands.size() == 1 && pointer_typed(operands.front()) &&
        resource_scalar(clang_getCursorType(expression)) == kernel::kBoolean) {
        tested = operands.front();
    } else if (kind == CXCursor_BinaryOperator && operands.size() == 2 && pointer_typed(operands[0]) &&
               pointer_typed(operands[1])) {
        const CXBinaryOperatorKind op = clang_getCursorBinaryOperatorKind(expression);
        if (op != CXBinaryOperator_EQ && op != CXBinaryOperator_NE) {
            return std::optional<Routes>{};
        }
        null_when_true = op == CXBinaryOperator_EQ;
        if (null_constant(operands[1])) {
            tested = operands[0];
        } else if (null_constant(operands[0])) {
            tested = operands[1];
        }
    }
    if (!tested.has_value()) {
        return std::optional<Routes>{};
    }
    auto pointer = pointer_value(*tested, depth + 1);
    if (!pointer) {
        return std::unexpected(std::move(pointer.error()));
    }
    if (!pointer->pointer.has_value()) {
        return std::unexpected(resource_refusal(expression, std::string(kDynamic),
                                                "a null test of a null pointer constant is not modeled by the "
                                                "resource program"));
    }
    auto routes = test_pointer(*pointer->pointer, expression);
    if (!routes) {
        return std::unexpected(std::move(routes.error()));
    }
    if (null_when_true) {
        std::swap(routes->when_true, routes->when_false);
        std::swap(routes->true_state, routes->false_state);
    }
    return std::optional<Routes>(std::move(*routes));
}

// `TestNull` of `pointer`. On its not-null route each object `pointer`
// guards opens, and one a non-throwing allocation made begins there, before
// anything else (MEM-014). On its null route those objects do not exist,
// every pointer designating one is null, and so is a pointer the lowering
// knew designates nothing live; one designating a live object keeps it, the
// route being one control never takes.
ResourceLowering::Lowered<ResourceLowering::Routes> ResourceLowering::test_pointer(resource::PointerVar pointer,
                                                                                   CXCursor at) {
    const PathState entry = state_;
    const std::uint32_t node = emit(resource::TestNull{pointer}, at);
    Routes routes;
    open_ = {OpenEnd{node, resource::EdgeKind::NotNull}};
    for (std::size_t index = 0; index < state_.unscoped.size(); ++index) {
        if (state_.unscoped[index].guard != pointer) {
            continue;
        }
        state_.unscoped[index].guard.reset();
        const std::optional<resource::ObjectState> begins = state_.unscoped[index].begins;
        if (!begins.has_value()) {
            continue;
        }
        const resource::PointerVar begun{program_.pointers++};
        const resource::Version contents = fresh_version();
        LiveObject& object = state_.unscoped[index].object;
        emit(resource::Begin{begun, pointer, object.leaves, 1, *begins, contents}, at);
        object.pointer = begun;
        object.state = *begins;
        object.version = contents;
        if (!object.runs.empty()) {
            object.runs = {LiveRun{0, object.leaves, *begins, contents}}; // MEM-064
        }
        state_.unscoped[index].begins.reset();
    }
    routes.when_true = std::move(open_);
    routes.true_state = state_;

    state_ = entry;
    std::vector<resource::RegionVar> gone;
    for (const Live& object : state_.unscoped) {
        if (object.guard == pointer) {
            gone.push_back(object.object.region);
        }
    }
    forget_guarded(pointer);
    for (Live& alias : state_.live) {
        if (alias.naming != Naming::Pointer || !alias.designates.has_value()) {
            continue;
        }
        const bool vanished = std::ranges::find(gone, *alias.designates) != gone.end();
        const bool stale = alias.alias == pointer && stale_alike(state_, alias, state_, alias);
        if (vanished || stale) {
            alias.designates.reset();
            alias.element.reset();
        }
    }
    routes.when_false = {OpenEnd{node, resource::EdgeKind::Null}};
    routes.false_state = state_;
    state_ = entry;
    open_.clear();
    return routes;
}

ResourceLowering::PathState ResourceLowering::route_state(const Routes& routes, bool when_true,
                                                          const PathState& otherwise) {
    const std::optional<PathState>& state = when_true ? routes.true_state : routes.false_state;
    return state.has_value() ? *state : otherwise;
}

// The routes of `a && b` (`both`) or `a || b` from those of `a` and of `b`,
// `b` lowered on the route `a` sends to it, and `entry` the state the
// condition was lowered in. The routes that leave from both operands meet
// where they go (MEM-050).
ResourceLowering::Lowered<ResourceLowering::Routes> ResourceLowering::meet_routes(Routes first, Routes second,
                                                                                  bool both, const PathState& entry,
                                                                                  CXCursor at) {
    Routes routes;
    std::vector<OpenEnd>& kept = both ? routes.when_true : routes.when_false;
    std::vector<OpenEnd>& met = both ? routes.when_false : routes.when_true;
    kept = std::move(both ? second.when_true : second.when_false);
    std::vector<OpenEnd> first_met = std::move(both ? first.when_false : first.when_true);
    std::vector<OpenEnd> second_met = std::move(both ? second.when_false : second.when_true);
    const bool tested = first.true_state || first.false_state || second.true_state || second.false_state;
    if (!tested) {
        met = std::move(first_met);
        met.insert(met.end(), second_met.begin(), second_met.end());
        return routes;
    }
    const PathState into_second = route_state(first, both, entry);
    (both ? routes.true_state : routes.false_state) = route_state(second, both, into_second);
    std::vector<Route> arriving;
    arriving.push_back(Route{std::move(first_met), route_state(first, !both, entry)});
    arriving.push_back(Route{std::move(second_met), route_state(second, !both, into_second)});
    std::vector<OpenEnd> outside = std::move(open_);
    if (Done joined = join(std::move(arriving), at); !joined) {
        return std::unexpected(std::move(joined.error()));
    }
    met = std::move(open_);
    (both ? routes.false_state : routes.true_state) = state_;
    open_ = std::move(outside);
    state_ = entry;
    return routes;
}

// ---------------------------------------------------------------------------
// Where routes meet.

// Before the routes in `routes` meet: the objects no scope ends must be the
// same on each, guarded on all or on none; their contents are joined as an
// automatic object's are; and a pointer that is null or designates nothing
// live on every route designates, on the first, an object it designates on
// another, so it is not taken to be null (MEM-056).
ResourceLowering::Done ResourceLowering::meet_dynamic(std::vector<Route>& routes, CXCursor at) {
    PathState& first = routes.front().state;
    for (std::size_t other = 1; other < routes.size(); ++other) {
        if (Done agreed = agree_dynamic(routes[other].state, first, at); !agreed) {
            return agreed;
        }
    }
    for (std::size_t index = 0; index < first.unscoped.size(); ++index) {
        Live& joined = first.unscoped[index];
        if (joined.guard.has_value()) {
            continue;
        }
        if (!joined.object.runs.empty()) {
            join_dynamic_runs(routes, index); // MEM-064
            continue;
        }
        bool same = true;
        for (std::size_t other = 1; other < routes.size(); ++other) {
            const LiveObject& arriving = routes[other].state.unscoped[index].object;
            same = same && arriving.version == joined.object.version;
            joined.object.state = std::min(joined.object.state, arriving.state);
        }
        if (!same) {
            joined.object.version = fresh_version();
        }
    }
    for (std::size_t index = 0; index < first.live.size(); ++index) {
        Live& here = first.live[index];
        if (here.naming != Naming::Pointer || here.designates.has_value()) {
            continue;
        }
        for (std::size_t other = 1; other < routes.size(); ++other) {
            const Live& there = routes[other].state.live[index];
            if (stale_alike(first, here, routes[other].state, there)) {
                here.designates = there.designates;
                here.element = there.element;
                break;
            }
        }
    }
    return {};
}

// The objects no scope ends are the same where `arriving` reaches `target`.
ResourceLowering::Done ResourceLowering::agree_dynamic(const PathState& arriving, const PathState& target,
                                                       CXCursor at) const {
    const bool same = std::ranges::equal(arriving.unscoped, target.unscoped, [](const Live& left, const Live& right) {
        return left.object.region == right.object.region && left.storage == right.storage &&
               left.guard == right.guard && left.begins == right.begins;
    });
    if (!same) {
        return std::unexpected(resource_refusal(at, std::string(kDynamic),
                                                "the objects 'new' made that exist where routes meet here differ, "
                                                "or are guarded on some routes only, which the resource program "
                                                "does not model"));
    }
    return {};
}

// Whether `here`, arriving in `arriving`, and `there`, in `target`, both
// designate nothing live, `there` not being null: an object deleted or out
// of scope, or none.
bool ResourceLowering::stale_alike(const PathState& arriving, const Live& here, const PathState& target,
                                   const Live& there) {
    const auto dead = [](const PathState& state, const std::optional<resource::RegionVar>& region) {
        if (!region.has_value()) {
            return true;
        }
        const auto holds = [&](const Live& object) {
            return object.object.region == *region;
        };
        const bool automatic = std::ranges::any_of(
            state.live, [&](const Live& object) { return object.naming == Naming::Object && holds(object); });
        return !automatic && std::ranges::none_of(state.unscoped, holds);
    };
    return there.designates.has_value() && dead(target, there.designates) && dead(arriving, here.designates);
}

// A loop's head gives the contents of every object no scope ends a version
// of its own, as it does an automatic object's (MEM-050).
void ResourceLowering::rejoin_dynamic() {
    for (Live& object : state_.unscoped) {
        if (!object.guard.has_value() && !object.object.runs.empty()) {
            collapse_runs(object.object, true); // MEM-064
        } else if (!object.guard.has_value()) {
            object.object.version = fresh_version();
        }
    }
}

} // namespace cppl::clangbridge::detail
