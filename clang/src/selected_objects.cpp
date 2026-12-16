#include "aggregate_values.hpp"
#include "cppl/clang/ast.hpp"
#include "places.hpp"
#include "statements.hpp"

#include <clang-c/Index.h>
#include <cstddef>
#include <optional>
#include <utility>
#include <vector>

// A value of a class or an array a condition selects, `c ? a : b` (C++
// [expr.cond]). C++ evaluates one arm, as whatever it is -- an object it
// copies, a braced list, a construction, a call -- so the statement whose
// whole value it is, is lowered once on each route the condition selects with
// that arm standing for it, as a statement reading storage in an arm is
// (selections.cpp, statements.hpp).
namespace cppl::clangbridge::detail {

using bridge::children_of;

namespace {

// The expression that gives `value`, seen through the copies and moves C++
// defines memberwise and the nodes that keep its value. A conversion of a
// derived object to its base is none of them.
CXCursor giving(CXCursor value) {
    for (unsigned depth = 0; depth < kMaxExpressionDepth && clang_Cursor_isNull(value) == 0; ++depth) {
        value = aggregates::copied_value(value);
        const CXCursorKind kind = clang_getCursorKind(value);
        if ((kind != CXCursor_ParenExpr && kind != CXCursor_UnexposedExpr) ||
            bridge::handed_upcast(value).has_value()) {
            break;
        }
        const std::vector<CXCursor> inner = children_of(value);
        if (inner.size() != 1 ||
            !bridge::same_modeled_value(bridge::convert_type(clang_getCursorType(value)),
                                        bridge::convert_type(clang_getCursorType(inner.front())))) {
            break;
        }
        value = inner.front();
    }
    return value;
}

} // namespace

std::optional<SelectedValue> selected_object(CXCursor value) {
    const CXCursor selection = giving(value);
    if (clang_Cursor_isNull(selection) != 0 || clang_getCursorKind(selection) != CXCursor_ConditionalOperator) {
        return std::nullopt;
    }
    const std::vector<CXCursor> parts = children_of(selection);
    Type type = bridge::convert_type(clang_getCursorType(selection));
    if (parts.size() != 3 || !aggregates::structural(type)) {
        return std::nullopt;
    }
    SelectedValue selected{parts[0], parts[1], parts[2], {}, selection};
    selected.constant.type = std::move(type);
    selected.constant.location = bridge::presumed_location(clang_getCursorLocation(selection));
    return selected;
}

CXCursor given_object(CXCursor value, const std::vector<ChosenArm>& chosen) {
    for (std::size_t followed = 0; followed <= chosen.size(); ++followed) {
        const std::optional<SelectedValue> selected = selected_object(value);
        const ChosenArm* taken = selected ? chosen_for(chosen, selected->selection) : nullptr;
        if (taken == nullptr || !taken->arm) {
            break;
        }
        taken->read = true;
        value = *taken->arm;
    }
    return value;
}

} // namespace cppl::clangbridge::detail
