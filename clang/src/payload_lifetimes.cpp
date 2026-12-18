#include "access.hpp"
#include "cppl/source/representation.hpp"
#include "lowering.hpp"
#include "places.hpp"
#include "refused_casts.hpp"
#include "sum_types.hpp"
#include "write_scan.hpp"

#include <algorithm>
#include <clang-c/Index.h>
#include <cstddef>
#include <cstdint>
#include <optional>
#include <string>
#include <vector>

// What replacing the payload a std::optional, a std::variant or a std::expected
// holds reads after it is gone (SPEC.md STDMODEL-003 to STDMODEL-005, 12.10).
//
// `emplace` destroys the payload held and then constructs one from its
// arguments, which it takes by reference; so does an assignment that leaves a
// variant holding another alternative, or an expected holding a value where it
// held an error (C++ [optional.assign], [variant.assign], [variant.mod],
// [expected.object.assign]). An argument that names the payload held, or a part
// of it, is then read after its lifetime ended, which is undefined
// ([basic.life]): `o.emplace(*o)`, `v.emplace<1>(std::get<0>(v))` and
// `e = e.error()`. The value of `*o + 1` is computed before the call, and may
// be given.
namespace cppl::clangbridge::detail {

using bridge::children_of;
using bridge::designated_object;
using bridge::strip_parens;

namespace {

bool returns_reference(CXCursor call) {
    const CXTypeKind returned = clang_getCanonicalType(clang_getCursorResultType(clang_getCursorReferenced(call))).kind;
    return returned == CXType_LValueReference || returned == CXType_RValueReference;
}

// Adds to `objects` each expression naming an object that `argument`, bound to a
// reference, may designate: the object itself, either arm of `?:`, the last
// operand of a comma, what an assignment or `++x` yields, the operand of a cast
// to a reference, and any operand of a call returning one, as `std::max(*o, n)`
// does. An argument that is a value designates an object made for it alone.
void designated_by(CXCursor argument, std::vector<CXCursor>& objects, unsigned depth = 0) {
    const CXCursor expression = designated_object(argument);
    if (depth > kMaxExpressionDepth || payload_access(expression).has_value()) {
        objects.push_back(expression);
        return;
    }
    const std::vector<CXCursor> operands = children_of(expression);
    const auto each = [&](std::size_t from, std::size_t to) {
        for (std::size_t index = from; index < to && index < operands.size(); ++index) {
            if (clang_isExpression(clang_getCursorKind(operands[index])) != 0) {
                designated_by(operands[index], objects, depth + 1);
            }
        }
    };
    switch (clang_getCursorKind(expression)) {
        case CXCursor_DeclRefExpr:
        case CXCursor_MemberRefExpr:
        case CXCursor_ArraySubscriptExpr:
            objects.push_back(expression);
            return;
        case CXCursor_ConditionalOperator:
            each(1, operands.size());
            return;
        case CXCursor_CompoundAssignOperator:
            each(0, 1);
            return;
        case CXCursor_BinaryOperator: {
            const CXBinaryOperatorKind op = clang_getCursorBinaryOperatorKind(expression);
            if (op == CXBinaryOperator_Assign) {
                each(0, 1);
            } else if (op == CXBinaryOperator_Comma) {
                each(1, 2);
            }
            return;
        }
        case CXCursor_UnaryOperator: {
            const CXUnaryOperatorKind op = clang_getCursorUnaryOperatorKind(expression);
            if (op == CXUnaryOperator_Deref) {
                objects.push_back(expression);
            } else if (op == CXUnaryOperator_PreInc || op == CXUnaryOperator_PreDec) {
                each(0, 1);
            }
            return;
        }
        case CXCursor_CStyleCastExpr:
        case CXCursor_CXXStaticCastExpr:
        case CXCursor_CXXFunctionalCastExpr:
        case CXCursor_CXXConstCastExpr:
        case CXCursor_CXXReinterpretCastExpr:
        case CXCursor_CXXDynamicCastExpr:
            if (!casts_to_value(expression)) {
                each(0, operands.size());
            }
            return;
        case CXCursor_CallExpr:
            if (returns_reference(expression)) {
                each(0, operands.size());
            }
            return;
        default:
            each(0, operands.size());
            return;
    }
}

// The object whose payload, or whose payload's payload, `object` names a part
// of, and `object` itself where it names no payload.
CXCursor outermost_holder(CXCursor object) {
    object = strip_parens(object);
    for (std::size_t depth = 0; depth < kMaxPlaceDepth; ++depth) {
        const std::optional<PayloadAccess> payload = payload_access(object);
        if (!payload.has_value()) {
            break;
        }
        object = strip_parens(payload->call.object);
    }
    return object;
}

} // namespace

// Whether the storage `first` names may be part of the storage `second` names,
// or the other way about, as far as `may_alias` decides it of what the body
// tracks. A name that resolves to no storage is a temporary, which nothing else
// names, only where it is a call that returns a value.
bool BodyLowering::may_share(CXCursor first, CXCursor second, const Locals& locals) const {
    const std::optional<ResolvedAccess> left = resolve_access(first);
    const std::optional<ResolvedAccess> right = resolve_access(second);
    const auto temporary = [](CXCursor object) {
        return clang_getCursorKind(object) == CXCursor_CallExpr && !returns_reference(object);
    };
    if (!left.has_value() || !right.has_value()) {
        return (left.has_value() || !temporary(first)) && (right.has_value() || !temporary(second));
    }
    const auto named = [&](const ResolvedAccess& access, const Local& entry) {
        return clang_equalCursors(entry.declaration, access.declaration) != 0 && !entry.referent.has_value() &&
               !entry.binder.has_value() && entry.is_deref() == access.dereferenced &&
               (access.dereferenced || paths_overlap(entry.path, access.path));
    };
    // Storage a pointer reaches may be any a pointer can: another pointee, a
    // caller's, or a local whose address was taken.
    const auto reachable = [&](const ResolvedAccess& access) {
        return access.dereferenced || std::ranges::any_of(locals, [&](const Local& entry) {
                   return named(access, entry) &&
                          (entry.external || escaped.contains(clang_hashCursor(entry.declaration)));
               });
    };
    if (left->dereferenced || right->dereferenced) {
        return reachable(*left) && reachable(*right);
    }
    return std::ranges::any_of(locals, [&](const Local& one) {
        return named(*left, one) && std::ranges::any_of(locals, [&](const Local& other) {
                   return named(*right, other) && may_alias(one, other);
               });
    });
}

// Why `call`, which replaces the payload its object holds, reads one of its
// arguments after that payload's lifetime ended, or nothing where it does not. An
// assignment never destroys the payload it is given where that is the one the
// object holds already, which it assigns in place, and an engaged optional's
// always is.
std::optional<std::string> BodyLowering::destroyed_operand(const SumCall& call, const Locals& locals) const {
    const source::RepresentationKind family = call.type.representation.kind;
    const bool assigns = call.name == "operator=";
    const std::optional<std::uint32_t> established = assigns ? assigned_payload(call) : std::nullopt;
    if (assigns ? !established.has_value() || family == source::RepresentationKind::Optional : call.name != "emplace") {
        return std::nullopt;
    }
    const CXCursor target = outermost_holder(call.object);
    for (const CXCursor argument : call.arguments) {
        std::vector<CXCursor> objects;
        designated_by(argument, objects);
        for (const CXCursor object : objects) {
            const std::optional<PayloadAccess> payload = payload_access(object);
            if (established.has_value() && payload.has_value() && payload->path.empty() &&
                established == payload->projection && clang_equalTypes(payload->call.written, call.written) != 0) {
                continue;
            }
            if (may_share(outermost_holder(object), target, locals)) {
                return "'" + std::string(source::describe_model(family)) + "::" + call.name +
                       "' destroys the payload held before it constructs the new one from its argument, which may name "
                       "that payload or a part of it; copy the argument to a local first (SPEC.md "
                       "DEFINEDBEHAVIOR-014)";
            }
        }
    }
    return std::nullopt;
}

} // namespace cppl::clangbridge::detail
