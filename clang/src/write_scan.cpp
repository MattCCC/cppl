#include "write_scan.hpp"

#include "access.hpp"
#include "call_objects.hpp"
#include "closures.hpp"
#include "cppl/clang/ast.hpp"
#include "cppl/source/representation.hpp"
#include "cppl/source/storage.hpp"
#include "decompositions.hpp"
#include "field_separation.hpp"
#include "overflow_builtins.hpp"
#include "places.hpp"
#include "product_types.hpp"
#include "sequences.hpp"
#include "signature.hpp"
#include "smart_pointers.hpp"
#include "sum_types.hpp"

#include <algorithm>
#include <clang-c/Index.h>
#include <cstddef>
#include <optional>
#include <unordered_set>
#include <vector>

// Which storage a body or a loop writes, and which locals a pointer or an
// unmodeled write may reach (RFC 0014 §4, §6): the scans the lowering runs over
// a body before it lowers a statement of it.
namespace cppl::clangbridge::detail {

using bridge::children_of;
using bridge::strip_parens;

// Whether two paths into one object may name overlapping storage: one runs
// through the other, or they part only at a step that decides nothing. A
// symbolic element may be any element, so it overlaps every sibling element.
bool paths_overlap(const std::vector<PlaceStep>& lhs, const std::vector<PlaceStep>& rhs) {
    const std::size_t common = std::min(lhs.size(), rhs.size());
    for (std::size_t step = 0; step < common; ++step) {
        if (lhs[step].kind == PlaceStep::Kind::SymbolicElement || rhs[step].kind == PlaceStep::Kind::SymbolicElement) {
            continue;
        }
        // `p->x` and `p[0].x` name one member by paths of different shapes.
        if (lhs[step].kind != rhs[step].kind) {
            return true;
        }
        if (lhs[step].index != rhs[step].index) {
            return false;
        }
    }
    return true;
}

namespace {

// Marks every entry a write to the storage at `path` of the object
// `declaration` names may land on: the entries of the object whose path runs
// through the storage written or into it. A sibling member is distinct storage
// and is left alone.
void mark_storage(CXCursor declaration, const std::vector<PlaceStep>& path, const WriteScan& scan) {
    for (std::size_t index = 0; index < scan.locals->size(); ++index) {
        const Local& entry = (*scan.locals)[index];
        if (clang_equalCursors(entry.declaration, declaration) != 0 && paths_overlap(entry.path, path)) {
            (*scan.written)[entry.referent.value_or(index)] = true;
        }
    }
}

void mark_access(const ResolvedAccess& access, const WriteScan& scan) {
    mark_storage(access.declaration, access.path, scan);
}

// What the reference `declaration` is bound to, where a value selects it: an
// element at a term, or what a pointer designates. An element of a vector, a
// string or a span is the alias analysis's to reach (`mark_sequence_writes`).
std::optional<ResolvedAccess> selected_storage(CXCursor declaration, unsigned depth = 0) {
    if (depth > kMaxExpressionDepth || clang_getCursorKind(declaration) != CXCursor_VarDecl) {
        return std::nullopt;
    }
    const CXTypeKind kind = clang_getCanonicalType(clang_getCursorType(declaration)).kind;
    const CXCursor initializer = clang_Cursor_getVarDeclInitializer(declaration);
    if ((kind != CXType_LValueReference && kind != CXType_RValueReference) || clang_Cursor_isNull(initializer) != 0) {
        return std::nullopt;
    }
    const CXCursor named = strip_parens(initializer);
    if (clang_getCursorKind(named) == CXCursor_DeclRefExpr) {
        return selected_storage(clang_getCursorReferenced(named), depth + 1);
    }
    std::optional<ResolvedAccess> access = resolve_access(named);
    if (!access || selects_sequence_element(named) || (!access->dereferenced && access->symbolic_indices.empty())) {
        return std::nullopt;
    }
    return access;
}

// Marks the object `object` names whole. A payload of a std::optional, a
// std::variant or a std::expected is part of the value holding it, so writing
// one writes that value (payload_writes.cpp).
void mark_object(CXCursor object, const WriteScan& scan) {
    object = strip_parens(object);
    for (std::size_t depth = 0; depth < kMaxPlaceDepth; ++depth) {
        const std::optional<PayloadAccess> payload = payload_access(object);
        if (!payload.has_value()) {
            break;
        }
        object = strip_parens(payload->call.object);
    }
    if (clang_getCursorKind(object) == CXCursor_DeclRefExpr) {
        mark_named(clang_getCursorReferenced(object), scan);
    }
    if (const auto access = resolve_access(object); access && !access->dereferenced) {
        mark_access(*access, scan);
    }
}

void mark_write(CXCursor cursor, const WriteScan& scan, unsigned nesting = 0);

// Every write in `root`, and in the bodies of the lambdas its calls run.
void mark_writes_in(CXCursor root, const WriteScan& scan, unsigned nesting) {
    struct Visit {
        const WriteScan* scan;
        unsigned nesting;
    } visit{&scan, nesting};
    clang_visitChildren(
        root,
        [](CXCursor child, CXCursor parent, CXClientData data) {
            const auto& state = *static_cast<const Visit*>(data);
            // libclang can omit the initializer's root from this walk.
            // Retain the written parameter on entry and across loops.
            if (const auto init = capture_initializer(child, parent); clang_Cursor_isNull(init) == 0) {
                if (const auto step = capture_update(init))
                    mark_write(*step, *state.scan, state.nesting);
            }
            mark_write(child, *state.scan, state.nesting);
            return CXChildVisit_Recurse;
        },
        &visit);
}

void mark_write(CXCursor cursor, const WriteScan& scan, unsigned nesting) {
    const CXCursorKind kind = clang_getCursorKind(cursor);
    // At body entry keep the scalar parameters whose values a later
    // closure copy needs, even when the original closure only reads them.
    if (kind == CXCursor_VarDecl && local_copy_operand(cursor)) {
        if (const auto lambda = closure_lambda(cursor)) {
            if (const auto captures = captures_of(*lambda)) {
                for (const CapturedCopy& member : captures->copied) {
                    mark_storage(member.name, {}, scan);
                }
            }
        }
    }
    // A call of a lambda this body follows runs the lambda's body where the
    // call stands, so what that body writes is written here (SPEC.md
    // CONSTRUCT-078). A lambda cannot name itself, so this ends; the bound
    // only makes that plain.
    if (const std::optional<ClosureCall> lambda = closure_call(cursor); lambda && nesting < kMaxExpressionDepth) {
        // Outside a call, the places of its private copies are named by
        // their initializers. The body names the source variables instead.
        // Carry the actual members through a loop containing this call,
        // including a call nested in a different closure (EXPR-029, LOOP-005).
        if (const auto captures = captures_of(lambda->lambda);
            captures && captures->may_write_copies(lambda->call_operator)) {
            if (local_copy_operand(lambda->closure)) {
                mark_storage(lambda->closure, {}, scan);
            }
            for (const CapturedCopy& copy : captures->copied) {
                // At function entry the copy has not been made. Keep the
                // source parameter as a place from which to create it.
                mark_storage(copy.name, {}, scan);
                mark_storage(copy.copy, {}, scan);
            }
            // Init-captures have their own declarations. The body walk
            // below already finds them by those declarations.
        }
        mark_writes_in(body_of(lambda->call_operator), scan, nesting + 1);
    }
    const bool assigns =
        (kind == CXCursor_BinaryOperator && clang_getCursorBinaryOperatorKind(cursor) == CXBinaryOperator_Assign) ||
        kind == CXCursor_CompoundAssignOperator;
    bool updates = false;
    if (kind == CXCursor_UnaryOperator) {
        const enum CXUnaryOperatorKind op = clang_getCursorUnaryOperatorKind(cursor);
        updates = op == CXUnaryOperator_PreInc || op == CXUnaryOperator_PostInc || op == CXUnaryOperator_PreDec ||
                  op == CXUnaryOperator_PostDec;
    }
    // A write of a std::optional, std::variant or std::expected writes its
    // object whole (SPEC.md STDMODEL-003 to STDMODEL-005), and `swap` the one
    // it is given as well.
    if (const std::optional<SumCall> call = sum_call(cursor); call && is_sum_write(*call)) {
        mark_object(call->object, scan);
        if (call->name == "swap" && !call->arguments.empty()) {
            mark_object(call->arguments.front(), scan);
        }
    }
    // A checked arithmetic builtin writes the object it takes the address of
    // (SPEC.md ARITH-017).
    if (const std::optional<OverflowBuiltin> builtin = overflow_builtin(cursor);
        builtin && clang_Cursor_isNull(builtin->object) == 0) {
        mark_named(clang_getCursorReferenced(builtin->object), scan);
    }
    // `std::get` designates a component and a pair's or a tuple's construction
    // reads the values it is given; neither writes.
    if (std::vector<CXCursor> given;
        kind == CXCursor_CallExpr && !component_access(cursor) && !product_elements(cursor, given)) {
        const auto callee = clang_getCursorReferenced(cursor);
        const auto parameters = parameters_of(callee);
        bool writes = std::ranges::any_of(
            parameters, [&](CXCursor parameter) { return source::may_write(passing_at(callee, parameter)); });
        // A member function may write its object through `this`, and a call
        // that writes anything may write the object through an alias
        // (SPEC.md CLASS-011).
        // `a = b` written between two objects of one class writes `a` whole,
        // whichever assignment operator Clang selected (TRUST.md
        // TCB-AGGREGATE-001).
        if (clang_getCursorKind(callee) == CXCursor_CXXMethod && clang_Cursor_getNumArguments(cursor) == 2 &&
            (clang_CXXMethod_isCopyAssignmentOperator(callee) != 0 ||
             clang_CXXMethod_isMoveAssignmentOperator(callee) != 0)) {
            const CXCursor assigned = bridge::handed_object(clang_Cursor_getArgument(cursor, 0));
            if (payload_access(assigned)) {
                mark_object(assigned, scan);
            } else if (const auto access = resolve_access(assigned)) {
                mark_access(*access, scan);
            }
        }
        if (has_implicit_object(callee)) {
            const auto receiver = receiver_of(callee, nullptr);
            const auto object = call_object(cursor, callee);
            if (receiver && object && (writes || receiver->writes())) {
                writes = true;
                mark_access(ResolvedAccess{cursor, object->path, false, {}, object->receiver, object->declaration},
                            scan);
            }
        }
        if (writes) {
            for (std::size_t index = 0; index < parameters.size(); ++index) {
                if (!source::aliases_storage(passing_of(clang_getCursorType(parameters[index]))))
                    continue;
                const auto argument =
                    bridge::handed_object(call_argument(cursor, callee, static_cast<unsigned>(index)));
                if (mark_named(clang_getCursorReferenced(argument), scan)) {
                    continue;
                }
                if (const auto access = resolve_access(argument)) {
                    mark_access(*access, scan);
                }
            }
        }
    }
    if (!assigns && !updates) {
        return;
    }
    const std::vector<CXCursor> operands = children_of(cursor);
    if (operands.empty()) {
        return;
    }
    CXCursor target = operands[0];
    while (clang_getCursorKind(target) == CXCursor_ParenExpr) {
        const std::vector<CXCursor> inner = children_of(target);
        if (inner.size() != 1) {
            return;
        }
        target = inner[0];
    }
    if (clang_getCursorKind(target) != CXCursor_DeclRefExpr) {
        // An element of a vector, a string or a span is storage of the
        // container it belongs to or views, not of the object named here; what
        // a write to one reaches is decided with the alias analysis, in
        // `mark_sequence_writes` (RFC 0020 §3).
        if (const std::optional<SequenceCall> element = sequence_call(target);
            element && !element->constructor && element->name == "operator[]" && source::is_sequence(element->family)) {
            return;
        }
        if (const auto owned = owner_place(target, *scan.locals); owned && *owned) {
            (*scan.written)[**owned] = true;
            return;
        }
        if (payload_access(target)) {
            mark_object(target, scan);
            return;
        }
        // Writing a member or an element writes the object it belongs to, so
        // the entries tracking that storage are the ones this reaches. Which of
        // them the write lands on is decided when the statement is lowered;
        // here it is only a question of which entries must be kept, and keeping
        // one that turns out untouched costs nothing.
        if (const auto access = resolve_access(target)) {
            mark_access(*access, scan);
        }
        return;
    }
    mark_named(clang_getCursorReferenced(target), scan);
}

} // namespace

// Records the locals and parameters `operand` may name a part of, in `found`.
// A reference is another name for what it is bound to, and the loop variable of
// a range-based `for` for an element of what the loop's hidden variables walk,
// so whatever reaches storage through one reaches that storage. A name of a
// structured binding that makes a copy is recorded itself, and stands for the
// part of the copy it designates. An expression no access resolves may name a
// part of anything it names.
void record_storage(CXCursor operand, std::unordered_set<unsigned>& found, unsigned depth) {
    if (depth > kMaxExpressionDepth) {
        return;
    }
    operand = strip_parens(operand);
    const std::optional<ResolvedAccess> access = resolve_access(operand);
    if (!access) {
        for (const CXCursor child : children_of(operand)) {
            record_storage(child, found, depth + 1);
        }
        return;
    }
    const CXCursor declaration = access->declaration;
    const CXCursorKind kind = clang_getCursorKind(declaration);
    if (kind != CXCursor_VarDecl && kind != CXCursor_ParmDecl && !decomposition_of(declaration).has_value()) {
        return;
    }
    found.insert(clang_hashCursor(declaration));
    const CXCursor bound = clang_Cursor_getVarDeclInitializer(declaration);
    if (kind != CXCursor_VarDecl || clang_Cursor_isNull(bound) != 0) {
        return;
    }
    const CXTypeKind type = clang_getCanonicalType(clang_getCursorType(declaration)).kind;
    const bool reference = type == CXType_LValueReference || type == CXType_RValueReference;
    if (hidden_loop_variable(declaration) || (reference && !is_prvalue(bound))) {
        record_storage(bound, found, depth + 1);
    }
}

bool mark_named(CXCursor declaration, const WriteScan& scan) {
    if (const std::optional<std::size_t> local = written_storage(declaration, *scan.locals)) {
        (*scan.written)[*local] = true;
        // An element or a pointee is storage other entries may name too.
        if (const Local& entry = (*scan.locals)[*local]; entry.is_deref() || !entry.path.empty()) {
            mark_storage(entry.declaration, entry.path, scan);
        }
        return true;
    }
    // A reference decomposition can name a whole record whose leaves
    // have individual versions. No single written_storage entry names
    // it. Keep every leaf under the member, even before its first use.
    if (clang_getCursorKind(declaration) == CXCursor_UnexposedDecl) {
        if (const auto bound = binding_access(declaration)) {
            mark_access(*bound, scan);
            return true;
        }
    }
    const std::optional<ResolvedAccess> selected = selected_storage(declaration);
    if (selected) {
        mark_access(*selected, scan);
    }
    return selected.has_value();
}

// Marks the `std::array` the range-based `for` `loop` iterates by its name: its
// elements are places a subscript at a term forms, whose array is followed
// element by element even where the body only reads it.
void mark_iterated(CXCursor loop, const WriteScan& scan) {
    const std::vector<CXCursor> parts = children_of(loop);
    if (clang_getCursorKind(loop) != CXCursor_CXXForRangeStmt || parts.size() != 3) {
        return;
    }
    const CXCursor range = strip_parens(parts[1]);
    const CXType type = clang_getCanonicalType(clang_getCursorType(range));
    if (clang_getCursorKind(range) != CXCursor_DeclRefExpr || type.kind != CXType_Record || !element_count(type)) {
        return;
    }
    if (const std::optional<ResolvedAccess> access = resolve_access(range)) {
        mark_access(*access, scan);
    }
}

// The locals whose address this body takes, by Clang's resolution of `&x` and
// of an array decaying to a pointer.
//
// A local absent from this set cannot be the pointee of any pointer in the
// body, so a write through a pointer cannot reach it. That is the only
// precision claimed here: everything address-taken stays permanently at risk,
// because a pointer formed on one path may be written through on another
// (RFC 0014 §4, §6).
//
// A subscript consumes the decay of its base. No other expression can
// use that pointer. Still visit the index and record an enclosing &a[i].
// For refinements, the hidden iterators of a range-based for stay confined
// too. For aliasing keep rows that can decay again and all range iterators.
static std::unordered_set<unsigned> scan_escapes(CXCursor body, bool for_aliasing) {
    std::unordered_set<unsigned> escaped;
    const auto record = [&escaped](CXCursor operand) {
        record_storage(operand, escaped);
    };
    const auto names_array = [](CXCursor cursor) {
        return clang_getCursorKind(cursor) == CXCursor_DeclRefExpr &&
               clang_getCanonicalType(clang_getCursorType(cursor)).kind == CXType_ConstantArray;
    };
    // Recursive rather than `clang_visitChildren`: whether a decay escapes
    // depends on what consumes it, and only the parent knows that.
    const auto walk = [&record, &names_array, for_aliasing](auto&& self, CXCursor cursor) -> void {
        const auto kind = clang_getCursorKind(cursor);
        if (!for_aliasing && kind == CXCursor_CXXForRangeStmt) {
            for (const auto part : children_of(cursor)) {
                if (!names_array(strip_parens(part))) {
                    self(self, part);
                }
            }
            return;
        }
        // A checked arithmetic builtin's `&x` writes `x` and outlives the call
        // in no pointer: only its operands are walked (SPEC.md ARITH-016).
        if (const std::optional<OverflowBuiltin> builtin = overflow_builtin(cursor)) {
            self(self, builtin->left);
            self(self, builtin->right);
            const CXCursor address = strip_parens(builtin->address);
            if (clang_getCursorKind(address) != CXCursor_UnaryOperator) {
                self(self, builtin->address);
            }
            return;
        }
        if (kind == CXCursor_ArraySubscriptExpr) {
            const auto children = children_of(cursor);
            if (children.size() == 2) {
                // The base's own decay is consumed here. Anything further
                // inside it is not, so a base that is not a plain array name
                // is walked as usual.
                const CXCursor base = strip_parens(children[0]);
                if (!names_array(base) ||
                    (for_aliasing &&
                     clang_getArrayElementType(clang_getCanonicalType(clang_getCursorType(base))).kind ==
                         CXType_ConstantArray)) {
                    self(self, children[0]);
                }
                self(self, children[1]);
                return;
            }
        }
        if (kind == CXCursor_UnaryOperator && clang_getCursorUnaryOperatorKind(cursor) == CXUnaryOperator_AddrOf) {
            const auto children = children_of(cursor);
            if (children.size() == 1) {
                record(children[0]);
            }
        }
        if (names_array(cursor)) {
            record(cursor);
        }
        for (const auto child : children_of(cursor)) {
            self(self, child);
        }
    };
    walk(walk, body);
    return escaped;
}

std::unordered_set<unsigned> escaped_locals(CXCursor body) {
    return scan_escapes(body, true);
}

std::unordered_set<unsigned> unconfined_locals(CXCursor body) {
    return scan_escapes(body, false);
}

std::optional<std::size_t> written_storage(CXCursor declaration, const Locals& locals, unsigned depth) {
    if (const auto local = find_local(locals, declaration))
        return local;
    // A name a decomposition binds, declared where the scan does not hold it
    // yet, designates the member or element its decomposition selects.
    if (const auto bound = binding_access(declaration))
        return find_local(locals, bound->declaration, bound->path);
    if (depth > kMaxExpressionDepth || clang_getCursorKind(declaration) != CXCursor_VarDecl)
        return std::nullopt;
    const auto type = clang_getCanonicalType(clang_getCursorType(declaration));
    if (type.kind != CXType_LValueReference && type.kind != CXType_RValueReference)
        return std::nullopt;
    const CXCursor initializer = bridge::strip_parens(clang_Cursor_getVarDeclInitializer(declaration));
    if (clang_getCursorKind(initializer) == CXCursor_DeclRefExpr) {
        return written_storage(clang_getCursorReferenced(initializer), locals, depth + 1);
    }
    // A reference to a scalar member or element writes that member or element.
    const auto access = resolve_access(initializer);
    if (!access || access->dereferenced || !access->symbolic_indices.empty()) {
        return std::nullopt;
    }
    return find_local(locals, access->declaration, access->path);
}

void mark_writes(CXCursor root, const Locals& locals, std::vector<bool>& written) {
    WriteScan scan{&locals, &written};
    mark_write(root, scan);
    mark_writes_in(root, scan, 0);
    // A write may reach any other caller object. Within one resolved
    // object distinct member paths stay distinct even at a symbolic index.
    // An alias reached this way is not itself a second write.
    const std::vector<bool> direct = written;
    for (std::size_t target = 0; target < locals.size(); ++target) {
        const Local& place = locals[target];
        if (!direct[target] || !place.external)
            continue;
        for (std::size_t other = 0; other < locals.size(); ++other) {
            const Local& candidate = locals[other];
            if (!candidate.external || candidate.referent)
                continue;
            if (!place.is_deref() && !candidate.is_deref() &&
                clang_equalCursors(place.declaration, candidate.declaration) != 0 && place.diverges_from(candidate))
                continue;
            if (separate_record_fields(place, candidate))
                continue;
            written[other] = true;
        }
    }
}

} // namespace cppl::clangbridge::detail
