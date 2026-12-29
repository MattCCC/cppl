#include "access.hpp"
#include "bit_fields.hpp"
#include "bound_members.hpp"
#include "call_objects.hpp"
#include "constructors.hpp"
#include "continuation.hpp"
#include "conversions.hpp"
#include "cppl/clang/ast.hpp"
#include "cppl/source/location.hpp"
#include "cppl/source/representation.hpp"
#include "expressions.hpp"
#include "floating.hpp"
#include "lowering.hpp"
#include "nested_effects.hpp"
#include "places.hpp"
#include "product_types.hpp"
#include "signature.hpp"
#include "smart_pointers.hpp"
#include "static_storage.hpp"
#include "sum_types.hpp"
#include "types.hpp"
#include "union_members.hpp"

#include <algorithm>
#include <clang-c/Index.h>
#include <cstddef>
#include <cstdint>
#include <functional>
#include <map>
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
    if (is_prvalue(argument) || provided_construction(argument).has_value()) {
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
    note_product_models(target, library_models);
    if (const auto owned = owner_place(target, locals)) {
        if (!*owned)
            return reject(owned->error());
        return **owned;
    }
    // An element of a vector, a string or a span is written through its
    // element place at the current generation, owing its bound and the
    // element type's refinement (RFC 0020 §3, §6).
    if (!materialize_indices(target, locals)) {
        return std::nullopt;
    }
    if (is_sequence_subscript(target)) {
        const std::size_t before = locals.size();
        const auto element = resolve_sequence_element(target, locals, Capability::Kind::Writable);
        await_binding(locals, before);
        return element;
    }
    const auto access = resolve_access(target);
    // That `operator[]` of a `std::array` designates element `i` is what the
    // std::array model trusts of the library (TRUST.md TCB-LIB-007), for the
    // element a write reaches as for one a read forms, so a claim whose body
    // writes one rests on that model wherever the array is held: a local, a
    // member of the implicit object or of an object a reference designates
    // (TCB-LIB-010).
    if (access && access->library_array) {
        library_models.insert(source::RepresentationKind::StdArray);
    }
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
        await_binding(locals, before);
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
        if (locals[*storage].read_only) {
            return reject("parameter '" + take(clang_getCursorSpelling(access->declaration)) +
                          "' has no modeled writable storage: the object it designates is read here, and its "
                          "post-state is not stated member by member");
        }
        await_binding(locals, before);
        return storage;
    }
    // A member of the implicit object whose storage may overlap another
    // place, or change unseen, has no place to write (SPEC.md CLASS-010).
    if (clang_getCursorKind(target) == CXCursor_MemberRefExpr && on_implicit_object(target)) {
        // What a reference member of a destructor's class designates is a
        // place of its own (bound_members.hpp, SPEC.md CLASS-044).
        if (const std::optional<std::size_t> bound = bound_place(target, locals, signature)) {
            return bound;
        }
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

namespace {

// VERIFIED-030, VERIFIED-031. Two direct scalar reference parameters
// designating one object must have observed the same entry value. Equal
// values alone do not decide aliasing. An effective change in that case
// still invalidates the other place.
// No such inference is made for distinct native types, subobjects,
// indirect storage, or an observation lacking a value at entry. The target
// may be an output parameter. If it aliases the initialized observation,
// its parameter binding necessarily denotes that same initial value too.
// An uninitialized actual can only be handed separately (assigns_handed).
std::optional<Expr> equal_entries(const Signature& signature, const Local& target, const Local& other, CXCursor at) {
    const auto direct = [](const Local& local) {
        return local.external && !local.referent && !local.is_deref() && !local.formed_at && local.path.empty() &&
               !local.unreadable && !local.tracks_initialization && local.type.refinements.empty() &&
               local.type.bit_width == 0 && local.type.representation.kind == source::RepresentationKind::None &&
               (local.type.kind == TypeKind::Int || local.type.kind == TypeKind::Bool) &&
               clang_getCursorKind(local.declaration) == CXCursor_ParmDecl;
    };
    if (!direct(target) || !direct(other) || !other.assigned || other.initialization || !(target.type == other.type))
        return std::nullopt;
    const auto left = clang_getCanonicalType(clang_getCursorType(target.declaration));
    const auto right = clang_getCanonicalType(clang_getCursorType(other.declaration));
    if (left.kind != CXType_LValueReference || clang_equalTypes(left, right) == 0 ||
        clang_isVolatileQualifiedType(clang_getPointeeType(left)) != 0)
        return std::nullopt;
    const auto a = signature.position_of(target.declaration);
    const auto b = signature.position_of(other.declaration);
    if (!a || !b || *a == *b)
        return std::nullopt;
    const auto entry = [&](const Local& local, std::uint32_t position) {
        Expr value;
        value.type = local.type;
        value.location = presumed_location(clang_getCursorLocation(at));
        value.node = ParameterRef{position, local.spelling};
        return value;
    };
    Expr same = boolean_literal(false, at);
    same.node = Binary{BinaryOp::Equal, {entry(target, *a), entry(other, *b)}};
    return same;
}

} // namespace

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
    for (const Selectable& found : selectable_elements(locals, locals[storage])) {
        const Local& leaf = locals[found.entry];
        if (leaf.assigned || !leaf.initialization.has_value()) {
            continue;
        }
        Expr updated;
        updated.type = boolean_type();
        updated.location = value.location;
        updated.node =
            Conditional{{selects(locals[storage], found.positions, statement), boolean_literal(true, statement),
                         carried_value(locals, *leaf.initialization, statement)}};
        assigned[*leaf.initialization].version = next_version++;
        selected.emplace_back(*leaf.initialization, std::move(updated));
    }
    assigned[storage].assigned = true;
    const auto invalidated = invalidate_aliases(storage, assigned);
    // Number the possible unknown value before the version which reads
    // it, just as for every other binding in the VIR.
    struct Alias {
        std::uint32_t changed;
        Expr same;
    };
    std::map<std::size_t, Alias> aliases;
    for (const auto index : invalidated) {
        if (auto same = equal_entries(signature, locals[storage], locals[index], statement)) {
            aliases.emplace(index, Alias{assigned[index].version, std::move(*same)});
            assigned[index].version = next_version++;
        }
    }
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
        // Another element of the same array holds the value written where the
        // two are one element, and its own elsewhere (storage_reads.cpp).
        if (std::optional<Expr> kept = stored_value(locals, storage, version, index, formed_floor, statement)) {
            *body = bind(assigned[index].version, place_of(assigned, index), std::move(*kept), std::move(*body),
                         statement, assigned[index].type);
        } else if (auto found = aliases.find(index); found != aliases.end()) {
            auto& alias = found->second;
            // If the write puts back the observed value, aliasing makes
            // no difference. Otherwise a possibly aliased observation
            // remains unconstrained, including at a following call.
            Expr observed = carried_value(locals, index, statement);
            Expr changed = observed;
            changed.node = PlaceRef{alias.changed, place_of(locals, index)};
            Expr differs = boolean_literal(false, statement);
            differs.node = Binary{BinaryOp::NotEqual, {carried_value(assigned, storage, statement), observed}};
            Expr condition = boolean_literal(false, statement);
            condition.node =
                Conditional{{std::move(alias.same), std::move(differs), boolean_literal(false, statement)}};
            Expr next;
            next.type = observed.type;
            next.location = observed.location;
            next.node = Conditional{{std::move(condition), std::move(changed), std::move(observed)}};
            Expr bound = bind(assigned[index].version, place_of(assigned, index), std::move(next), std::move(*body),
                              statement, assigned[index].type);
            body->type = bound.type;
            body->node = UnknownVersion{alias.changed, place_of(locals, index), locals[index].type, {std::move(bound)}};
            body->location = presumed_location(clang_getCursorLocation(statement));
        } else {
            *body = unknown(assigned, index, std::move(*body), statement, valid);
        }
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
    return assign_then(statement, locals, [&](const Locals& assigned, const Expr&) {
        return lower_statements(next, assigned, depth + 1);
    });
}

std::optional<Expr> BodyLowering::assign_then(CXCursor statement, const Locals& locals, const AfterWrite& rest) {
    const std::vector<CXCursor> operands = children_of(statement);
    if (operands.size() != 2) {
        return reject("an assignment requires a target and a value");
    }
    // Before C++17 the value may be evaluated between the reads that select what
    // it is assigned to, so a call in it running unsafe code stands beside them.
    Locals state = locals;
    if (!signature.cxx17_or_later && !begin_unordered(statement, clang_getNullCursor(), state, Parts::Operands)) {
        return std::nullopt;
    }
    if (const std::optional<PayloadAccess> payload = payload_access(operands[0])) {
        return assign_payload(*payload, statement, operands[1], state, rest);
    }
    return assignment_operand(operands[1], state, [&](const Locals& after, Expr value) {
        return assign_value(statement, operands[0], std::move(value), after, rest);
    });
}

std::optional<Expr> BodyLowering::assignment_operand(CXCursor given, const Locals& locals, const Resume& assign) {
    Locals state = locals;
    std::vector<std::size_t> invalidated;
    auto evaluated = evaluate(given, state, invalidated);
    if (!evaluated) {
        return std::nullopt;
    }
    const auto* call = std::get_if<Call>(&evaluated->node);
    if (invalidated.empty() && (!call || call->effects.empty())) {
        return assign(state, std::move(*evaluated));
    }
    // SPEC: VERIFIED-032, VERIFIED-040, STORAGE-010. The call may
    // change the very index the target uses. Form the left operand in
    // the scope of the call result, its writes and all invalidations.
    if (!signature.cxx17_or_later) {
        return reject(
            "a writing call on the right of an assignment requires C++17 assignment ordering (SPEC.md EXPR-002)");
    }
    return sequence_evaluated(given, std::move(*evaluated), anonymous_place("the assigned call result"), state,
                              invalidated, assign);
}

std::optional<Expr> BodyLowering::assign_value(CXCursor statement, CXCursor target, Expr value, const Locals& locals,
                                               const AfterWrite& rest) {
    Locals state = locals;
    if (!begin_unordered(target, clang_getNullCursor(), state)) {
        return std::nullopt;
    }
    auto local = aggregates::activate_member(function, target, state);
    if (!local)
        local = written_local(target, state);
    if (!local || !end_unordered(state)) {
        return std::nullopt;
    }
    const Type type = state[*local].type;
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
    // An assignment is one update of every object the place lies in, which
    // owes its refinement of the value the update leaves, after what a call in
    // the assigned value left (refined_objects.cpp).
    return write_then(written, std::move(value), statement, state, [&](const Locals& assigned) {
        return owing_in_turn(state, assigned, statement, [&](const Locals& settled) {
            return rest(settled, carried_value(settled, settled[written].referent.value_or(written), statement));
        });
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
    return update_then(statement, locals,
                       [&](const Locals& updated, const Expr&) { return lower_statements(next, updated, depth + 1); });
}

std::optional<BinaryOp> BodyLowering::update_operation(CXCursor statement) {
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
    return op;
}

// The place an update reads and then writes, which owes both capabilities.
// Neither entails the other, so both are required explicitly (RFC 0014 §3). A
// container element read here is formed at the current generation and bound
// before the statement, like any element the statement reads (RFC 0020 §3).
std::optional<std::size_t> BodyLowering::updated_local(CXCursor target, Locals& state) {
    if (const std::optional<std::string> refused = volatile_read_refusal(target)) {
        return reject("an update reads what it writes, and " + *refused);
    }
    if (!materialize_indices(target, state)) {
        return std::nullopt;
    }
    const std::size_t before = state.size();
    if (const CXCursor named = strip_parens(target); clang_getCursorKind(named) == CXCursor_DeclRefExpr) {
        if (const auto binding = find_binding(state, clang_getCursorReferenced(named))) {
            if (const auto& unreadable = state[*binding].unreadable) {
                return reject(*unreadable);
            }
        }
    }
    if (is_sequence_subscript(target)) {
        if (!resolve_sequence_element(target, state, Capability::Kind::Readable)) {
            return std::nullopt;
        }
    } else if (const auto access = resolve_access(strip_parens(target)); access && access->dereferenced) {
        if (!resolve_storage(strip_parens(target), state, Capability::Kind::Readable)) {
            return rejection.empty() ? reject("updating through a pointer requires a readable capability")
                                     : std::nullopt;
        }
    }
    await_binding(state, before);
    return written_local(target, state);
}

std::optional<Expr> BodyLowering::update_then(CXCursor statement, const Locals& locals, const AfterWrite& rest) {
    const std::optional<BinaryOp> op = update_operation(statement);
    if (!op) {
        return std::nullopt;
    }
    const std::vector<CXCursor> operands = children_of(statement);
    if (const std::optional<PayloadAccess> payload = payload_access(operands[0])) {
        return update_payload(*payload, statement, locals, rest);
    }

    // The place is read after the amount is evaluated, whose calls may run
    // unsafe code that reaches it.
    Locals state = locals;
    if (!begin_unordered(statement, clang_getNullCursor(), state)) {
        return std::nullopt;
    }
    const std::optional<std::size_t> local = updated_local(operands[0], state);
    if (!local) {
        return std::nullopt;
    }
    // The update reads the place it writes, through the one read path.
    const std::size_t written = *local;
    const Expr previous = read_place(state, state[written].referent.value_or(written), operands[0]);
    const Type stored = state[written].type;
    const std::string name = state[written].spelling;
    std::optional<Expr> value = updated_value(statement, *op, stored, name, previous, state);
    if (!value || !end_unordered(state)) {
        return std::nullopt;
    }
    return write_then(written, std::move(*value), statement, state, [&](const Locals& updated) {
        return owing_objects(updated, statement, [&](const Locals& settled) {
            return rest(settled, effect_of(statement) == Effect::Postfix
                                     ? previous
                                     : carried_value(settled, settled[written].referent.value_or(written), statement));
        });
    });
}

std::optional<Expr> BodyLowering::updated_value(CXCursor statement, BinaryOp op, const Type& stored,
                                                const std::string& name, const Expr& previous, Locals& state) {
    const std::vector<CXCursor> operands = children_of(statement);
    const CXCursor updated = strip_parens(operands[0]);
    // The expression's resolved type is the element, member or referent
    // being updated, not the declaration of its containing object or pointer.
    const CXType updated_type = clang_getCanonicalType(clang_getCursorType(updated));
    const bool shift = op == BinaryOp::ShiftLeft || op == BinaryOp::ShiftRight;
    // No `bool` is incremented or decremented since C++17.
    if (stored.kind != TypeKind::Float && !integral(stored) &&
        (stored.kind != TypeKind::Bool || operands.size() != 2)) {
        return reject("updating '" + name + "' requires an integral promotion whose computation type is not modeled");
    }
    // A bit-field is read, and its update converted back, at its declared type;
    // storing the result into its width is the write's own step (bit_fields.cpp).
    Type declared = stored.bit_width != 0 ? convert_type(updated_type) : stored;
    declared.refinements.clear();

    Expr current = widened_bit_field(previous, updated, signature.refinements);

    Type computation = declared;
    if (stored.kind != TypeKind::Float && (shift || operands.size() == 1)) {
        // A shift computes at the promoted type of the place alone, and adding
        // one to it does not change that type, whose rank is at least `int`'s.
        std::optional<Type> promoted = promoted_type(stored, updated_type, signature.int_width);
        if (!promoted) {
            return reject("updating '" + name + "' has a promoted computation type that is not modeled");
        }
        computation = std::move(*promoted);
    }

    Expr amount;
    if (operands.size() == 2) {
        if (!materialize(operands[1], state)) {
            return std::nullopt;
        }
        amount = build_expression(operands[1], signature, state, 0);
        const bool stated = !std::holds_alternative<Unsupported>(amount.node);
        if (shift) {
            // A shift count keeps its own promoted type (SPEC.md ARITH-005).
            if (stated && !integral(amount.type)) {
                return reject("shifting '" + name + "' by '" + amount.type.spelling + "' is not modeled");
            }
        } else {
            // Clang leaves the place as written and converts the right operand
            // to the type the operation is computed in, so that operand's
            // resolved type is the computation type ([expr.ass],
            // [expr.arith.conv]): a `float` updated by a `double` is computed
            // in `double`, as is an `int`, and the result converted back.
            const CXType computed = clang_getCursorType(operands[1]);
            Type common = convert_type(computed);
            if (stated) {
                const bool computes = common.kind == TypeKind::Float
                                          ? floating_pair(declared, common)
                                          : stored.kind != TypeKind::Float && integral(common) &&
                                                !promoted_before_arithmetic(computed) && amount.type.bit_width == 0;
                if (!computes || !same_modeled_value(common, amount.type)) {
                    return reject("updating '" + name + "' of type '" + stored.spelling + "' by '" +
                                  amount.type.spelling + "' is a conversion that is not modeled");
                }
                computation = std::move(common);
            }
        }
    } else {
        amount.type = computation;
        amount.location = presumed_location(clang_getCursorLocation(statement));
        amount.node = IntLiteral{1};
    }

    // The operation is stated at its computation type, so its definedness is
    // owed there, and the conversions on either side of it owe theirs. The
    // promotion and the usual arithmetic conversion of an integer keep or
    // reduce the value read exactly as one conversion to the computation type
    // does.
    const auto converted = [&](Expr operand, const Type& type) {
        const std::string from = operand.type.spelling;
        std::optional<Expr> given = scalar_conversion(std::move(operand), type, statement);
        return given ? std::move(*given)
                     : unsupported_expression(statement, "updating '" + name + "' converts '" + from + "' to '" +
                                                             type.spelling + "', which is not modeled");
    };
    Expr value;
    value.type = computation;
    value.location = presumed_location(clang_getCursorLocation(statement));
    current = converted(std::move(current), computation);
    // A floating update is the floating operation it names, by one where it
    // is an increment or a decrement (floating.cpp).
    if (computation.kind == TypeKind::Float) {
        const std::optional<FloatOperation> operation = op == BinaryOp::Add   ? FloatOperation::Add
                                                        : op == BinaryOp::Sub ? FloatOperation::Sub
                                                        : op == BinaryOp::Mul ? FloatOperation::Mul
                                                        : op == BinaryOp::Div ? std::optional{FloatOperation::Div}
                                                                              : std::nullopt;
        if (!operation.has_value()) {
            return reject("updating '" + name + "' of type '" + stored.spelling +
                          "' is modeled only by '+=', '-=', '*=', '/=', '++' and '--'");
        }
        if (operands.size() == 1) {
            amount.node =
                Floating{FloatOperation::Literal,
                         stored.width == 32 ? std::uint64_t{0x3F80'0000U} : std::uint64_t{0x3FF0'0000'0000'0000U},
                         {}};
        }
        value.node = Floating{*operation, 0, {std::move(current), std::move(amount)}};
    } else {
        value.node = Binary{op, {std::move(current), std::move(amount)}};
    }
    return converted(std::move(value), declared);
}

} // namespace cppl::clangbridge::detail
