#include "access.hpp"
#include "call_objects.hpp"
#include "conversions.hpp"
#include "cppl/clang/ast.hpp"
#include "cppl/source/location.hpp"
#include "cppl/source/representation.hpp"
#include "expressions.hpp"
#include "lowering.hpp"
#include "places.hpp"
#include "sequences.hpp"
#include "signature.hpp"
#include "static_storage.hpp"
#include "types.hpp"

#include <algorithm>
#include <clang-c/Index.h>
#include <cstddef>
#include <cstdint>
#include <functional>
#include <optional>
#include <string>
#include <utility>
#include <variant>
#include <vector>

// The one write of tracked storage in a verified body (SPEC.md 12.10, RFC 0014
// §5): the place a write targets, resolved as a read is, the storage a
// reference the callee only reads designates, and assignments and compound
// updates, each charged the place's refinement.
namespace cppl::clangbridge::detail {

using bridge::children_of;
using bridge::presumed_location;
using bridge::strip_parens;
using bridge::take;

// The place a write targets, resolved the same way a read is.
//
// Every write form - a local, a member, an element, a member of a member -
// resolves through the one access resolver, so a write reaches exactly the
// place written and leaves every place disjoint from it alone (SPEC.md
// 12.10). Only storage this body tracks is ever written.
// The caller storage a reference parameter the callee only reads designates:
// the place this body tracks there, or none for a temporary, which no one
// names after the call. A callee with unsafe code may write that storage
// through the reference (TRUST.md TCB-UNSAFE-004), so an object this body
// reads only as one value, whose post-state no member-by-member effect can
// state, is refused there.
std::optional<std::optional<std::size_t>> BodyLowering::read_reference(CXCursor argument, Locals& locals,
                                                                       CXCursor callee, bool unsafe_callee) {
    if (is_prvalue(argument)) {
        return std::optional<std::size_t>{};
    }
    if (unsafe_callee) {
        if (const auto access = resolve_access(strip_parens(argument)); access && !access->dereferenced) {
            const std::optional<std::size_t> whole = find_local(locals, access->declaration);
            if (whole.has_value() && locals[locals[*whole].referent.value_or(*whole)].read_only) {
                return reject("'" + take(clang_getCursorSpelling(access->declaration)) +
                              "' designates an object this body reads as one value, and it is handed by "
                              "reference to '" +
                              qualified_name_of(callee) +
                              "', whose unsafe code may write it; its post-state is not stated member by member "
                              "(TRUST.md TCB-UNSAFE-004)");
            }
        }
    }
    const std::optional<std::size_t> local = written_local(argument, locals);
    if (!local) {
        return std::nullopt;
    }
    return std::optional<std::optional<std::size_t>>{local};
}

std::optional<std::size_t> BodyLowering::written_local(CXCursor target, Locals& locals) {
    target = strip_parens(target);
    // That `operator[]` of a `std::array` designates element `i` is what the
    // std::array model trusts of the library (TRUST.md TCB-LIB-007), for the
    // element a write reaches as for one a read forms, so a claim whose body
    // writes one rests on that model wherever the array is held: a local, a
    // member of the implicit object or of an object a reference designates
    // (TCB-LIB-010).
    if (const std::optional<SequenceCall> call = sequence_call(target);
        call && call->family == source::RepresentationKind::StdArray && !call->constructor) {
        library_models.insert(source::RepresentationKind::StdArray);
    }
    // An element of a vector, a string or a span is written through its
    // element place at the current generation, owing its bound and the
    // element type's refinement (RFC 0020 §3, §6).
    if (is_sequence_subscript(target)) {
        const std::size_t before = locals.size();
        const auto element = resolve_sequence_element(target, locals, Capability::Kind::Writable);
        for (std::size_t index = before; index < locals.size(); ++index) {
            formed_derefs.push_back(locals[index]);
        }
        return element;
    }
    const auto access = resolve_access(target);
    // A write through a pointer is a write to the pointee place, and owes
    // `writable` there. `readable` does not suffice: an output buffer may
    // be writable and not readable, and a readable one may not be written
    // (RFC 0014 §3, SPEC.md VERIFIED-038).
    if (access && access->dereferenced) {
        const std::size_t before = locals.size();
        const auto storage = resolve_storage(target, locals, Capability::Kind::Writable);
        if (!storage) {
            return rejection.empty() ? reject("writing through a pointer requires a memory capability this "
                                              "implementation could not resolve")
                                     : std::nullopt;
        }
        // A pointee written for the first time still needs an entry value:
        // the write establishes the next version, and the version before it
        // must exist for that to be well formed.
        for (std::size_t index = before; index < locals.size(); ++index) {
            if (locals[index].is_deref()) {
                formed_derefs.push_back(locals[index]);
            }
        }
        return storage;
    }
    // A symbolic subscript is written through the same place machinery as
    // any other element: the index owes its bound, and the write reaches
    // every element that may be the one selected.
    if (access && !access->symbolic_indices.empty()) {
        const std::size_t before = locals.size();
        const auto storage = resolve_symbolic_element(locals, *access);
        if (!storage) {
            return rejection.empty() ? reject("this subscript does not name tracked storage") : std::nullopt;
        }
        for (std::size_t index = before; index < locals.size(); ++index) {
            if (locals[index].symbolic) {
                formed_derefs.push_back(locals[index]);
            }
        }
        return storage;
    }
    // A member of the implicit object whose storage may overlap another
    // place, or change unseen, has no place to write (SPEC.md CLASS-010).
    if (clang_getCursorKind(target) == CXCursor_MemberRefExpr && on_implicit_object(target)) {
        if (const std::optional<std::string> unmodeled = unmodeled_member(target)) {
            return reject(*unmodeled + " (SPEC.md CLASS-010, CLASS-015)");
        }
    }
    if (!access) {
        if (clang_getCursorKind(target) == CXCursor_ArraySubscriptExpr) {
            return reject("this subscript does not name one tracked element: writing through a variable index "
                          "requires the extent obligations of RFC 0014, which are not implemented");
        }
        if (clang_getCursorKind(target) == CXCursor_MemberRefExpr) {
            return reject("this member's object is not tracked storage of this body, so writing it has no modeled "
                          "effect");
        }
        return reject("only a local variable is assigned in a modeled body");
    }
    const CXCursor declaration = access->declaration;
    const std::string name = take(clang_getCursorSpelling(declaration));
    const std::optional<std::size_t> local = find_binding(locals, declaration, access->path);
    if (local && locals[locals[*local].referent.value_or(*local)].read_only) {
        return reject("parameter '" + name +
                      "' has no modeled writable storage: the object it designates is "
                      "read here, and its post-state is not stated member by member");
    }
    if (!local) {
        if (!access->path.empty()) {
            return reject("this member's object is not tracked storage of this body, so writing it has no modeled "
                          "effect");
        }
        if (clang_getCursorKind(declaration) == CXCursor_ParmDecl) {
            return reject("parameter '" + name + "' has no modeled writable storage");
        }
        if (const std::optional<std::string> shared = shared_storage_refusal(declaration)) {
            return reject(*shared);
        }
        return reject("'" + name + "' is not a local of this body");
    }
    // A reference to a container element is written only while the storage
    // it was bound to is unchanged (STDMODEL-015).
    if (std::optional<std::string> stale = stale_borrow(locals, *local)) {
        return reject(std::move(*stale));
    }
    return local;
}

std::optional<Expr> BodyLowering::write(std::size_t local, Expr value, CXCursor statement, const Continuation& next,
                                        const Locals& locals, unsigned depth) {
    return write_then(local, std::move(value), statement, locals,
                      [&](const Locals& assigned) { return lower_statements(next, assigned, depth + 1); });
}

// Writes `value` to `local`, then lowers what follows the write in the
// state it leaves, with `rest`: what follows a statement, or the next of
// several writes one statement makes.
std::optional<Expr> BodyLowering::write_then(std::size_t local, Expr value, CXCursor statement, const Locals& locals,
                                             const std::function<std::optional<Expr>(const Locals&)>& rest) {
    const std::uint32_t version = next_version++;
    Locals assigned = locals;
    const std::size_t storage = locals[local].referent.value_or(local);
    assigned[storage].version = version;
    // The first write a path makes to a local declared without an initializer
    // assigns it, and its flag says so from here on (SPEC.md
    // DEFINEDBEHAVIOR-010).
    std::optional<std::pair<std::size_t, std::uint32_t>> flagged;
    const std::optional<std::size_t> initialization_flag = locals[storage].initialization;
    if (!locals[storage].assigned && initialization_flag.has_value()) {
        flagged.emplace(*initialization_flag, next_version++);
        assigned[flagged->first].version = flagged->second;
    }
    // A write through a variable index assigns the element it selects: each
    // element's flag becomes whether it was that one or was already assigned.
    std::vector<std::pair<std::size_t, Expr>> selected;
    for (const auto& [element, position] : selectable_elements(locals, locals[storage])) {
        const Local& leaf = locals[element];
        if (leaf.assigned || !leaf.initialization.has_value()) {
            continue;
        }
        Expr updated;
        updated.type = boolean_type();
        updated.location = value.location;
        updated.node = Conditional{{selects(locals[storage], position, statement), boolean_literal(true, statement),
                                    carried_value(locals, *leaf.initialization, statement)}};
        assigned[*leaf.initialization].version = next_version++;
        selected.emplace_back(*leaf.initialization, std::move(updated));
    }
    assigned[storage].assigned = true;
    const auto invalidated = invalidate_aliases(storage, assigned);
    std::optional<Expr> body = rest(assigned);
    if (!body) {
        return std::nullopt;
    }
    // The version an assignment establishes is a value entering the local's
    // declared type exactly as the declaration's was, so it carries the same
    // type - refinement and all. Dropping it here would let a write into a
    // refined local escape the obligation its declaration owed (SPEC.md 17.2).
    Type required = locals[storage].type;
    auto require = [&](const Type& type) {
        for (const auto& refinement : type.refinements)
            if (std::ranges::find(required.refinements, refinement) == required.refinements.end())
                required.refinements.push_back(refinement);
    };
    require(locals[local].type);
    valid_versions.insert(version);
    // A place the write may reach holds afterwards either its previous
    // value or the one written, and the write is charged the place's
    // refinement too. Its new version is therefore valid exactly when the
    // previous one was, and is then known to hold a value of its type
    // (SPEC.md REFINE-060, CLASS-010).
    for (const auto index : invalidated) {
        require(locals[index].type);
        const bool valid = valid_versions.contains(locals[index].version);
        if (valid) {
            valid_versions.insert(assigned[index].version);
        }
        *body = unknown(assigned, index, std::move(*body), statement, valid);
    }
    if (flagged.has_value()) {
        *body = bind(flagged->second, place_of(assigned, flagged->first), boolean_literal(true, statement),
                     std::move(*body), statement, boolean_type());
    }
    for (auto& [flag, updated] : selected) {
        *body = bind(assigned[flag].version, place_of(assigned, flag), std::move(updated), std::move(*body), statement,
                     boolean_type());
    }
    return bind(version, place_of(locals, local), std::move(value), std::move(*body), statement, required);
}

std::optional<Expr> BodyLowering::lower_assignment(CXCursor statement, const Continuation& next, const Locals& locals,
                                                   unsigned depth) {
    return assign_then(statement, locals, [&](const Locals& assigned, std::size_t, const Expr&) {
        return lower_statements(next, assigned, depth + 1);
    });
}

std::optional<Expr> BodyLowering::assign_then(CXCursor statement, const Locals& locals, const AfterWrite& rest) {
    const std::vector<CXCursor> operands = children_of(statement);
    if (operands.size() != 2) {
        return reject("an assignment requires a target and a value");
    }
    Locals state = locals;
    const std::optional<std::size_t> local = written_local(operands[0], state);
    if (!local) {
        return std::nullopt;
    }
    const Type type = state[*local].type;
    std::vector<std::size_t> invalidated;
    auto evaluated = evaluate(operands[1], state, invalidated);
    if (!evaluated)
        return std::nullopt;
    Expr value = std::move(*evaluated);
    if (!invalidated.empty())
        return reject("assignment call has uncertain aliases; use a separate call statement");
    // C++ evaluates the assigned value before the place it is assigned to
    // (C++17 [expr.ass]). A call there that may replace a container's storage
    // leaves an element or an element reference resolved on the left
    // designating storage that may be gone (SPEC.md STDMODEL-015).
    if (std::optional<std::string> stale = stale_borrow(state, *local)) {
        return reject(std::move(*stale));
    }
    if (!generation_current(state, state[*local])) {
        return reject("the value assigned to this container element is computed by a call that may replace the "
                      "container's storage; make that call a statement of its own");
    }
    if (!std::holds_alternative<Unsupported>(value.node) && !same_modeled_value(type, value.type)) {
        return reject("assigning '" + value.type.spelling + "' to '" + state[*local].spelling + "' of type '" +
                      type.spelling + "' is a conversion that is not modeled");
    }
    const std::size_t written = *local;
    const Expr previous = carried_value(state, state[written].referent.value_or(written), statement);
    // An assignment is one update of every object the place lies in, which
    // owes its refinement of the value the update leaves, after what a call in
    // the assigned value left (refined_objects.cpp).
    return write_then(written, std::move(value), statement, state, [&](const Locals& assigned) {
        return owing_in_turn(state, assigned, statement,
                             [&](const Locals& settled) { return rest(settled, written, previous); });
    });
}

// `x += e`, `x -= e`, `x *= e`, `x /= e`, `x %= e`, `x <<= e`, `x >>= e`,
// `x &= e`, `x |= e`, `x ^= e`, `++x`, `x++`, `--x` and `x--` as statements.
// Each is the assignment `x = x op e` (or `x op 1`), with the computation
// performed at the resolved arithmetic type and the result converted to the
// storage type. Only explicitly established computation types are admitted;
// every modeled operation and conversion owes its ordinary definedness and
// refinement obligations (SPEC.md ARITH-013, EXPR-018, 12.8).
std::optional<Expr> BodyLowering::lower_update(CXCursor statement, const Continuation& next, const Locals& locals,
                                               unsigned depth) {
    return update_then(statement, locals, [&](const Locals& updated, std::size_t, const Expr&) {
        return lower_statements(next, updated, depth + 1);
    });
}

std::optional<Expr> BodyLowering::update_then(CXCursor statement, const Locals& locals, const AfterWrite& rest) {
    const CXCursorKind kind = clang_getCursorKind(statement);
    const std::vector<CXCursor> operands = children_of(statement);
    BinaryOp op = BinaryOp::Unsupported;
    if (kind == CXCursor_CompoundAssignOperator) {
        const enum CXBinaryOperatorKind written = clang_getCursorBinaryOperatorKind(statement);
        if (written == CXBinaryOperator_AddAssign) {
            op = BinaryOp::Add;
        } else if (written == CXBinaryOperator_SubAssign) {
            op = BinaryOp::Sub;
        } else if (written == CXBinaryOperator_MulAssign) {
            op = BinaryOp::Mul;
        } else if (written == CXBinaryOperator_DivAssign) {
            op = BinaryOp::Div;
        } else if (written == CXBinaryOperator_RemAssign) {
            op = BinaryOp::Rem;
        } else if (written == CXBinaryOperator_ShlAssign) {
            op = BinaryOp::ShiftLeft;
        } else if (written == CXBinaryOperator_ShrAssign) {
            op = BinaryOp::ShiftRight;
        } else if (written == CXBinaryOperator_AndAssign) {
            op = BinaryOp::BitAnd;
        } else if (written == CXBinaryOperator_OrAssign) {
            op = BinaryOp::BitOr;
        } else if (written == CXBinaryOperator_XorAssign) {
            op = BinaryOp::BitXor;
        } else {
            return reject("compound assignment '" + take(clang_getBinaryOperatorKindSpelling(written)) +
                          "' is not modeled");
        }
        if (operands.size() != 2) {
            return reject("a compound assignment requires a target and a value");
        }
    } else {
        const enum CXUnaryOperatorKind written = clang_getCursorUnaryOperatorKind(statement);
        if (written == CXUnaryOperator_PreInc || written == CXUnaryOperator_PostInc) {
            op = BinaryOp::Add;
        } else if (written == CXUnaryOperator_PreDec || written == CXUnaryOperator_PostDec) {
            op = BinaryOp::Sub;
        } else {
            return reject(unmodeled_statement("operator '" + take(clang_getUnaryOperatorKindSpelling(written)) + "'"));
        }
        if (operands.size() != 1) {
            return reject("an increment or decrement requires one operand");
        }
    }

    Locals state = locals;
    const bool element = is_sequence_subscript(operands[0]);
    // A compound update reads the place and then writes it, so it owes both
    // capabilities. Neither entails the other, so both are required
    // explicitly (RFC 0014 §3). A container element read here is formed at
    // the current generation and bound before the statement, like any
    // element the statement reads (RFC 0020 §3).
    if (element) {
        const std::size_t before = state.size();
        if (!resolve_sequence_element(operands[0], state, Capability::Kind::Readable)) {
            return std::nullopt;
        }
        for (std::size_t formed = before; formed < state.size(); ++formed) {
            formed_derefs.push_back(state[formed]);
        }
    } else if (const auto access = resolve_access(strip_parens(operands[0])); access && access->dereferenced) {
        if (!resolve_storage(strip_parens(operands[0]), state, Capability::Kind::Readable)) {
            return rejection.empty() ? reject("updating through a pointer requires a readable capability")
                                     : std::nullopt;
        }
    }
    const std::optional<std::size_t> local = written_local(operands[0], state);
    if (!local) {
        return std::nullopt;
    }
    const Local target = state[*local];
    const std::string name = target.spelling;
    const CXCursor updated = strip_parens(operands[0]);
    // The expression's resolved type is the element, member or referent
    // being updated, not the declaration of its containing object or pointer.
    const CXType updated_type = clang_getCanonicalType(clang_getCursorType(updated));
    const bool promoted = target.type.kind != TypeKind::Float && promoted_before_arithmetic(updated_type);
    const bool shift = op == BinaryOp::ShiftLeft || op == BinaryOp::ShiftRight;
    const bool boolean = updated_type.kind == CXType_Bool && target.type.kind == TypeKind::Bool;
    // The ordinary bit-field lowering has its own narrower storage rules.
    // Do not infer the computation type from that storage width. No `bool` is
    // incremented or decremented since C++17.
    if (promoted && (target.type.bit_width != 0 || (boolean ? operands.size() != 2 : !integral(target.type)))) {
        return reject("updating '" + name + "' requires an integral promotion whose computation type is not modeled");
    }
    Type computation = target.type;
    computation.refinements.clear();

    // The update reads the place it writes, through the one read path.
    // The previous value is at the storage type, even if the arithmetic is
    // computed at another type (e.g. a postfix result).
    Expr current = read_place(state, target.referent.value_or(*local), operands[0]);
    const Expr previous = current;

    // Only ordinary lower-rank integer types and `bool` are promoted here;
    // extended integers, character types with special promotion rules, enums
    // and bit-fields are not inferred from their size.
    const bool lower_rank = boolean || updated_type.kind == CXType_Char_S || updated_type.kind == CXType_Char_U ||
                            updated_type.kind == CXType_SChar || updated_type.kind == CXType_UChar ||
                            updated_type.kind == CXType_Short || updated_type.kind == CXType_UShort;
    // States the computation at `int` or `unsigned int`, `width` bits wide on
    // this target, and converts the value read to it. The promotion is to int
    // exactly when int represents every value of the lower-rank type, and to
    // unsigned int otherwise. A non-shift then performs the usual arithmetic
    // conversion with an operand of this rank; a shift keeps the promotion.
    const auto compute_at = [&](std::uint16_t width, bool signed_operand) {
        const bool promotes_signed = boolean || target.type.is_signed || target.type.width < width;
        computation = Type{};
        computation.kind = TypeKind::Int;
        computation.width = width;
        computation.is_signed = promotes_signed && (shift || signed_operand);
        computation.spelling = computation.is_signed ? "int" : "unsigned int";
        if (!same_modeled_value(computation, current.type)) {
            current = boolean ? boolean_conversion(std::move(current), computation, statement)
                              : integral_conversion(std::move(current), computation, statement, false);
        }
    };
    const auto unmodeled_promotion = [&] {
        return reject("updating '" + name + "' has a promoted computation type that is not modeled");
    };

    Expr amount;
    if (operands.size() == 2) {
        if (!materialize(operands[1], state)) {
            return std::nullopt;
        }
        amount = build_expression(operands[1], signature, state, 0);
        if (promoted) {
            // A conservative target-aware ARITH-013 slice. The right operand
            // is an actual int or unsigned int resolved by Clang, so it tells
            // us the width of int on this target. No host sizeof(int) is used.
            const CXType rhs = clang_getCanonicalType(clang_getCursorType(operands[1]));
            if (!lower_rank || (rhs.kind != CXType_Int && rhs.kind != CXType_UInt) || !integral(amount.type) ||
                amount.type.bit_width != 0 || !same_modeled_value(amount.type, bridge::convert_type(rhs)) ||
                std::holds_alternative<Unsupported>(amount.node) || target.type.width > amount.type.width) {
                return unmodeled_promotion();
            }
            compute_at(amount.type.width, rhs.kind == CXType_Int);
            if (!shift && !same_modeled_value(computation, amount.type)) {
                amount = integral_conversion(std::move(amount), computation, statement, false);
            }
        }
        // A shift count keeps its own promoted type (SPEC.md ARITH-005).
        if (shift && !std::holds_alternative<Unsupported>(amount.node) && !integral(amount.type)) {
            return reject("shifting '" + name + "' by '" + amount.type.spelling + "' is not modeled");
        }
        if (!shift && !std::holds_alternative<Unsupported>(amount.node) &&
            !same_modeled_value(computation, amount.type)) {
            return reject("updating '" + name + "' of type '" + target.type.spelling + "' by '" + amount.type.spelling +
                          "' is a conversion that is not modeled");
        }
    } else {
        if (promoted) {
            // `x op 1` has no operand to tell the width of int: the driver
            // does, for the target the program is compiled for.
            if (!lower_rank || signature.int_width == 0 || target.type.width > signature.int_width) {
                return unmodeled_promotion();
            }
            compute_at(signature.int_width, true);
        }
        amount.type = computation;
        amount.location = presumed_location(clang_getCursorLocation(statement));
        amount.node = IntLiteral{1};
    }

    Expr value;
    value.type = computation;
    value.location = presumed_location(clang_getCursorLocation(statement));
    // A floating update is the floating operation it names, by one where it
    // is an increment or a decrement (floating.cpp).
    if (target.type.kind == TypeKind::Float) {
        const std::optional<FloatOperation> floating = op == BinaryOp::Add   ? FloatOperation::Add
                                                       : op == BinaryOp::Sub ? FloatOperation::Sub
                                                       : op == BinaryOp::Mul ? FloatOperation::Mul
                                                       : op == BinaryOp::Div ? std::optional{FloatOperation::Div}
                                                                             : std::nullopt;
        if (!floating.has_value()) {
            return reject("updating '" + name + "' of type '" + target.type.spelling +
                          "' is modeled only by '+=', '-=', '*=', '/=', '++' and '--'");
        }
        if (operands.size() == 1) {
            amount.node =
                Floating{FloatOperation::Literal,
                         target.type.width == 32 ? std::uint64_t{0x3F80'0000U} : std::uint64_t{0x3FF0'0000'0000'0000U},
                         {}};
        }
        value.node = Floating{*floating, 0, {std::move(current), std::move(amount)}};
    } else {
        value.node = Binary{op, {std::move(current), std::move(amount)}};
        if (promoted) {
            // Preserve the actual arithmetic node inside the conversion.
            // Definedness must be proved at the computation type before the
            // conversion and the destination refinement are checked.
            Type storage = target.type;
            storage.refinements.clear();
            value = boolean ? boolean_conversion(std::move(value), std::move(storage), statement)
                            : integral_conversion(std::move(value), std::move(storage), statement, false);
        }
    }
    const std::size_t written = *local;
    return write_then(written, std::move(value), statement, state, [&](const Locals& updated) {
        return owing_objects(updated, statement,
                             [&](const Locals& settled) { return rest(settled, written, previous); });
    });
}

} // namespace cppl::clangbridge::detail
