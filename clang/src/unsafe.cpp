#include "unsafe.hpp"

#include "access.hpp"
#include "aggregate_values.hpp"
#include "call_objects.hpp"
#include "closures.hpp"
#include "continuation.hpp"
#include "conversions.hpp"
#include "cppl/clang/ast.hpp"
#include "cppl/source/location.hpp"
#include "cppl/source/representation.hpp"
#include "cppl/source/storage.hpp"
#include "decompositions.hpp"
#include "implementation_entities.hpp"
#include "lowering.hpp"
#include "places.hpp"
#include "sequences.hpp"
#include "signature.hpp"
#include "statements.hpp"
#include "types.hpp"
#include "write_scan.hpp"

#include <algorithm>
#include <clang-c/CXSourceLocation.h>
#include <clang-c/Index.h>
#include <cstddef>
#include <cstdint>
#include <expected>
#include <functional>
#include <optional>
#include <ranges>
#include <string>
#include <unordered_map>
#include <unordered_set>
#include <utility>
#include <vector>

// Unsafe blocks (SPEC.md 26, TRUST.md TCB-UNSAFE-002 to TCB-UNSAFE-004): where
// the projector marked one, which callees may write through unsafe code what
// they are handed, what a block may change, and a block on a verified body's
// path, which is never lowered.
namespace cppl::clangbridge::detail {

using bridge::children_of;
using bridge::presumed_location;
using bridge::strip_parens;
using bridge::take;

namespace {

unsigned file_offset(CXSourceLocation location) {
    unsigned offset = 0;
    clang_getFileLocation(location, nullptr, nullptr, nullptr, &offset);
    return offset;
}

// Whether the label a `goto` names is written inside `block`, so the jump
// stays in it.
bool label_inside(CXCursor jump, CXCursor block) {
    const std::vector<CXCursor> parts = children_of(jump);
    if (parts.size() != 1 || clang_getCursorKind(parts.front()) != CXCursor_LabelRef) {
        return false;
    }
    const CXCursor label = clang_getCursorReferenced(parts.front());
    const CXSourceRange extent = clang_getCursorExtent(block);
    const unsigned at = file_offset(clang_getCursorLocation(label));
    return clang_getCursorKind(label) == CXCursor_LabelStmt && file_offset(clang_getRangeStart(extent)) <= at &&
           at < file_offset(clang_getRangeEnd(extent));
}

// A value of `type` nothing establishes: a fresh version for each scalar leaf,
// recorded in `leaves` to be bound around the path that reads it, assembled
// member by member for a record or an array (TRUST.md TCB-AGGREGATE-001). A
// record or array type that states a refinement, of the whole or of a member, is
// not formed: the value would claim to satisfy it, and a scalar's refinement is
// owed where the value is returned, a member's is not.
std::expected<Expr, std::string> unknown_value(const Type& type, const std::string& spelling, CXCursor at,
                                               std::uint32_t& next, std::vector<UnknownVersion>& leaves,
                                               unsigned depth) {
    Expr value;
    value.type = type;
    value.location = presumed_location(clang_getCursorLocation(at));
    const bool scalar = scalar_type(type);
    if (!type.refinements.empty() && (depth > 0 || !scalar)) {
        return std::unexpected("the value would have to satisfy the refinement '" + type.refinements.front().name +
                               "', which nothing establishes of it");
    }
    // A sum or a container is held as one value.
    using K = source::RepresentationKind;
    const bool whole = type.kind == TypeKind::Value && !carries_refinement(type) &&
                       (aggregates::held_whole(type) || type.representation.kind == K::Vector ||
                        type.representation.kind == K::String);
    if (scalar || whole) {
        Place place = BodyLowering::anonymous_place(spelling);
        value.node = PlaceRef{next, place};
        leaves.push_back(UnknownVersion{next++, std::move(place), type, {}});
        return value;
    }
    if (type.kind != TypeKind::Value || !aggregates::structural(type) || depth > kMaxPlaceDepth) {
        return std::unexpected("a value of type '" + type.spelling + "' is not modeled");
    }
    Aggregate assembled;
    for (const Type& projection : type.projections) {
        std::expected<Expr, std::string> part = unknown_value(projection, spelling, at, next, leaves, depth + 1);
        if (!part) {
            return part;
        }
        assembled.operands.push_back(std::move(*part));
    }
    value.node = std::move(assembled);
    return value;
}

// The statements by which control may leave an unsafe block other than by
// reaching its end, in the order they are written. A `break` or `continue`
// belonging to a loop or a `switch` inside the block stays inside it, and so
// does a `goto` to a label inside it; a lambda's `return` is the lambda's own.
// A computed `goto` names no label, so where it goes is not known.
std::optional<std::string> collect_exits(CXCursor cursor, CXCursor block, unsigned loops, unsigned breakable,
                                         unsigned depth, std::vector<CXCursor>& exits) {
    if (depth > kMaxExpressionDepth) {
        return "statements nested too deeply to follow";
    }
    const CXCursorKind kind = clang_getCursorKind(cursor);
    if (kind == CXCursor_LambdaExpr) {
        return std::nullopt;
    }
    if (kind == CXCursor_IndirectGotoStmt) {
        return "a computed goto, whose target is not known";
    }
    // SPEC: CONSTRUCT-104, INTERACT-018. Neither an asm label operand
    // nor a jump in an MS block is an ordinary GotoStmt. Fallthrough
    // alone does not cover the continuations of either statement.
    if (kind == CXCursor_GCCAsmStmt && clang_Cursor_isGCCAssemblyHasGoto(cursor)) {
        return "an asm goto with possible jumps";
    }
    if (kind == CXCursor_MSAsmStmt) {
        return "Microsoft inline assembly with unknown control flow";
    }
    // libclang shows no init-statement of these, and the analysis text writes
    // it before them only where it can tell their bodies end.
    if (kind == CXCursor_CXXForRangeStmt && range_for_initializes(cursor)) {
        return "a range-based for with an init-statement whose body is no block";
    }
    if (kind == CXCursor_SwitchStmt) {
        const std::optional<SelectionHead> head = selection_head(cursor);
        if (!head.has_value() || head->separator.has_value()) {
            return "a switch with an init-statement whose body is no block";
        }
    }
    if (kind == CXCursor_ReturnStmt || (kind == CXCursor_GotoStmt && !label_inside(cursor, block)) ||
        (kind == CXCursor_BreakStmt && breakable == 0) || (kind == CXCursor_ContinueStmt && loops == 0)) {
        exits.push_back(cursor);
        return std::nullopt;
    }
    const bool loop = kind == CXCursor_WhileStmt || kind == CXCursor_ForStmt || kind == CXCursor_DoStmt ||
                      kind == CXCursor_CXXForRangeStmt;
    const bool switches = kind == CXCursor_SwitchStmt;
    for (const CXCursor child : children_of(cursor)) {
        if (auto refused = collect_exits(child, block, loops + (loop ? 1U : 0U),
                                         breakable + (loop || switches ? 1U : 0U), depth + 1, exits)) {
            return refused;
        }
    }
    return std::nullopt;
}

bool is_cast(CXCursorKind kind) {
    return kind == CXCursor_CXXStaticCastExpr || kind == CXCursor_CXXConstCastExpr ||
           kind == CXCursor_CXXReinterpretCastExpr || kind == CXCursor_CXXDynamicCastExpr ||
           kind == CXCursor_CStyleCastExpr || kind == CXCursor_CXXFunctionalCastExpr;
}

std::vector<CXCursor> operands_of(CXCursor expression) {
    std::vector<CXCursor> operands = children_of(expression);
    std::erase_if(operands, [](CXCursor child) { return clang_isExpression(clang_getCursorKind(child)) == 0; });
    return operands;
}

// Whether `expression` names an element a view selects, or a member of one:
// storage of what the view designates, never of the view.
bool selects_viewed_element(CXCursor expression) {
    for (unsigned depth = 0; depth < kMaxExpressionDepth; ++depth) {
        expression = strip_parens(expression);
        if (const std::optional<SequenceCall> call = sequence_call(expression)) {
            if (call->constructor || call->name != "operator[]") {
                return false;
            }
            if (source::is_sequence_view(call->family)) {
                return true;
            }
            expression = call->object;
            continue;
        }
        const CXCursorKind kind = clang_getCursorKind(expression);
        const std::vector<CXCursor> operands = operands_of(expression);
        if ((kind != CXCursor_MemberRefExpr && kind != CXCursor_ArraySubscriptExpr) || operands.empty()) {
            return false;
        }
        expression = operands.front();
    }
    return false;
}

// Whether `cursor` names storage of `declaration`: the declaration itself, or a
// member or an element of it, parentheses, casts and value-preserving
// conversions aside. A dereference names what a pointer designates rather than
// the pointer's own storage, so it is not storage of the pointer.
//
// A member is part of its object, so writing one changes what the object holds.
// Asking only whether the declaration is named directly would miss `s.x = 5`,
// and an unsafe block writing a member of a parameter this body does not track
// would leave a stale value standing after it (SPEC.md UNSAFE-005). A place the
// model does not follow, one named through a cast or chosen by a condition, is
// still storage of the object it is named through.
bool rooted_in(CXCursor cursor, CXCursor declaration, unsigned depth = 0) {
    if (depth > kMaxExpressionDepth) {
        return true;
    }
    cursor = strip_parens(cursor);
    if (selects_viewed_element(cursor)) {
        return false;
    }
    if (const auto access = resolve_access(cursor)) {
        return !access->dereferenced && clang_equalCursors(access->declaration, declaration) != 0;
    }
    const std::vector<CXCursor> operands = operands_of(cursor);
    if (operands.empty()) {
        return false;
    }
    const CXCursorKind kind = clang_getCursorKind(cursor);
    if (kind == CXCursor_MemberRefExpr || kind == CXCursor_ArraySubscriptExpr) {
        const CXCursor object = strip_parens(operands.front());
        return clang_getCanonicalType(clang_getCursorType(object)).kind != CXType_Pointer &&
               rooted_in(object, declaration, depth + 1);
    }
    if (kind == CXCursor_ConditionalOperator) {
        return std::ranges::any_of(operands,
                                   [&](CXCursor operand) { return rooted_in(operand, declaration, depth + 1); });
    }
    const bool comma =
        kind == CXCursor_BinaryOperator && clang_getCursorBinaryOperatorKind(cursor) == CXBinaryOperator_Comma;
    return (is_cast(kind) || comma) && rooted_in(operands.back(), declaration, depth + 1);
}

// Whether code in `root` casts a `const` away, after which a `const` access
// path the code holds is none that only reads (TRUST.md TCB-UNSAFE-004).
bool casts_away_const(CXCursor root, unsigned depth = 0) {
    if (depth > kMaxExpressionDepth) {
        return true;
    }
    if (is_cast(clang_getCursorKind(root))) {
        if (const std::vector<CXCursor> operands = operands_of(root); !operands.empty()) {
            CXType given = clang_getCanonicalType(clang_getCursorType(operands.back()));
            CXType made = clang_getCanonicalType(clang_getCursorType(root));
            if (given.kind == CXType_Pointer && made.kind == CXType_Pointer) {
                given = clang_getPointeeType(given);
                made = clang_getPointeeType(made);
            }
            if (clang_isConstQualifiedType(given) != 0 && clang_isConstQualifiedType(made) == 0) {
                return true;
            }
        }
    }
    return std::ranges::any_of(children_of(root), [&](CXCursor child) { return casts_away_const(child, depth + 1); });
}

// Whether `call` runs member function `callee` written as an operator -- `s =
// t`, `s += t`, `s[i]`, `s(x)` -- rather than named on its object: Clang passes
// the object as the call's first argument, one more than the function has
// parameters, and names no member of it (SPEC.md CLASS-011).
bool called_as_operator(CXCursor call, CXCursor callee) {
    if (clang_getCursorKind(callee) != CXCursor_CXXMethod || clang_CXXMethod_isStatic(callee) != 0 ||
        clang_Cursor_getNumArguments(call) != clang_Cursor_getNumArguments(callee) + 1) {
        return false;
    }
    const std::vector<CXCursor> children = children_of(call);
    return !children.empty() && clang_getCursorKind(children.front()) != CXCursor_MemberRefExpr;
}

// Whether `callee` is a `const` subscript of a class of the library's, as `s[i]`
// of a `std::span` is: it selects an element and, as the library defines it,
// leaves its object as it was.
bool library_const_subscript(CXCursor callee) {
    return clang_CXXMethod_isConst(callee) != 0 && take(clang_getCursorSpelling(callee)) == "operator[]" &&
           library_entity(callee);
}

} // namespace

// The declaration the projector put just inside an unsafe block's `{`, when
// `statement` is such a block (SPEC.md 26). A nested block has none: it is part
// of the region holding it.
std::optional<CXCursor> unsafe_marker_of(CXCursor statement, const std::string& prefix) {
    if (prefix.empty() || clang_getCursorKind(statement) != CXCursor_CompoundStmt) {
        return std::nullopt;
    }
    const std::vector<CXCursor> children = children_of(statement);
    if (children.empty() || clang_getCursorKind(children.front()) != CXCursor_DeclStmt) {
        return std::nullopt;
    }
    const std::vector<CXCursor> declared = children_of(children.front());
    if (declared.size() != 1 || clang_getCursorKind(declared.front()) != CXCursor_VarDecl ||
        !take(clang_getCursorSpelling(declared.front())).starts_with(prefix + "unsafe_")) {
        return std::nullopt;
    }
    return declared.front();
}

// Every marked unsafe block a subtree holds.
std::vector<CXCursor> unsafe_blocks_in(CXCursor root, const std::string& prefix, unsigned depth) {
    std::vector<CXCursor> found;
    if (depth > kMaxExpressionDepth) {
        return found;
    }
    if (unsafe_marker_of(root, prefix).has_value()) {
        found.push_back(root);
        return found;
    }
    for (const CXCursor child : children_of(root)) {
        std::vector<CXCursor> inner = unsafe_blocks_in(child, prefix, depth + 1);
        found.insert(found.end(), inner.begin(), inner.end());
    }
    return found;
}

UnsafeRun unsafe_block(CXCursor marker) {
    return UnsafeRun{"the unsafe block at " + describe_location(marker), ""};
}

bool writes_unsafely(UnsafeEffects* effects, CXCursor callee) {
    if (effects == nullptr) {
        return false;
    }
    const bool member = has_implicit_object(callee);
    const bool hands = member || std::ranges::any_of(parameters_of(callee), [](CXCursor parameter) {
                           const CXType declared = clang_getCursorType(parameter);
                           return source::aliases_storage(passing_of(declared)) || designates_storage(declared);
                       });
    return hands && effects->of(callee);
}

namespace {

CXChildVisitResult collect_named(CXCursor cursor, CXCursor parent, CXClientData data) {
    auto& found = *static_cast<std::unordered_set<unsigned>*>(data);
    // What an init-capture binds or copies is named where the lambda is made.
    if (const CXCursor bound = capture_initializer(cursor, parent); clang_Cursor_isNull(bound) == 0) {
        collect_named(bound, cursor, data);
        clang_visitChildren(bound, collect_named, data);
        return CXChildVisit_Recurse;
    }
    if (clang_getCursorKind(cursor) != CXCursor_DeclRefExpr) {
        return CXChildVisit_Recurse;
    }
    const CXCursor declaration = clang_getCursorReferenced(cursor);
    const CXCursorKind kind = clang_getCursorKind(declaration);
    if (kind == CXCursor_VarDecl || kind == CXCursor_ParmDecl || decomposition_of(declaration).has_value()) {
        found.insert(clang_hashCursor(declaration));
    }
    if (const std::optional<BoundObject> bound = bound_object(declaration)) {
        found.insert(clang_hashCursor(bound->access.declaration));
    }
    // A span viewing a `std::array` names that array's storage (STDMODEL-014).
    if (const std::optional<CXCursor> array = viewed_array(declaration)) {
        found.insert(clang_hashCursor(clang_getCursorReferenced(*array)));
    }
    record_storage(cursor, found);
    return CXChildVisit_Recurse;
}

} // namespace

// The variables and parameters a subtree names, by Clang's resolution. A name
// a structured binding declares counts: it designates a member or element of
// the object the decomposition makes or designates, which `unsafe_reach`
// follows to every place of that object; a reference names what it is bound to
// as well.
std::unordered_set<unsigned> named_declarations(CXCursor root) {
    std::unordered_set<unsigned> named;
    clang_visitChildren(root, collect_named, &named);
    return named;
}

namespace {

// An integer local initialized by a direct read of another integer gets
// only its value. Require the complete declaration subtree to be that read,
// so no alias, capture, call or second declarator is lost with it.
bool integer_copy(CXCursor statement) {
    if (clang_getCursorKind(statement) != CXCursor_DeclStmt) {
        return false;
    }
    const auto declarations = bridge::written_children_of(statement);
    if (declarations.size() != 1 || clang_getCursorKind(declarations.front()) != CXCursor_VarDecl) {
        return false;
    }
    const CXCursor variable = declarations.front();
    const CXTypeKind type = clang_getCanonicalType(clang_getCursorType(variable)).kind;
    if (type < CXType_Bool || type > CXType_Int128) {
        return false;
    }
    const auto parts = bridge::written_children_of(variable);
    if (parts.size() != 1 || !clang_equalCursors(parts.front(), clang_Cursor_getVarDeclInitializer(variable)) ||
        clang_getCursorKind(parts.front()) != CXCursor_UnexposedExpr) {
        return false;
    }
    const auto read = bridge::written_children_of(parts.front());
    if (read.size() != 1 || clang_getCursorKind(read.front()) != CXCursor_DeclRefExpr ||
        !bridge::written_children_of(read.front()).empty()) {
        return false;
    }
    const CXCursor source = clang_getCursorReferenced(read.front());
    const CXCursorKind kind = clang_getCursorKind(source);
    return (kind == CXCursor_VarDecl || kind == CXCursor_ParmDecl) &&
           clang_getCanonicalType(clang_getCursorType(source)).kind == type;
}

} // namespace

// Only skip an entire, direct statement of this block. A second use of
// the same name, even in another block, still exposes it as before.
std::unordered_set<unsigned> unsafe_storage_names(CXCursor block) {
    std::unordered_set<unsigned> named;
    for (const CXCursor statement : bridge::written_children_of(block)) {
        if (!integer_copy(statement)) {
            collect_named(statement, block, &named);
            clang_visitChildren(statement, collect_named, &named);
        }
    }
    return named;
}

namespace {

// `casting` states that the code casts a `const` away, so a `const` reference
// it binds may be written through as well.
bool rebinds(CXCursor root, CXCursor declaration, UnsafeEffects* effects, bool casting, unsigned depth) {
    if (depth > kMaxExpressionDepth) {
        return true;
    }
    const auto writable = [&](CXCursor reference) {
        const source::ParameterPassing passing = passing_of(clang_getCursorType(reference));
        return source::may_write(passing) || (casting && source::aliases_storage(passing));
    };
    const CXCursorKind kind = clang_getCursorKind(root);
    const std::vector<CXCursor> children = children_of(root);
    if (kind == CXCursor_LambdaExpr) {
        std::unordered_set<unsigned> captured = named_declarations(root);
        return captured.contains(clang_hashCursor(declaration));
    }
    // A register output can assign a parameter without an assignment
    // expression. Memory operands can expose its address too. Never keep
    // an unversioned parameter named by opaque assembly (TCB-UNSAFE-002).
    if (kind == CXCursor_GCCAsmStmt && named_declarations(root).contains(clang_hashCursor(declaration))) {
        return true;
    }
    if (((kind == CXCursor_BinaryOperator && clang_getCursorBinaryOperatorKind(root) == CXBinaryOperator_Assign) ||
         kind == CXCursor_CompoundAssignOperator) &&
        !children.empty() && rooted_in(children.front(), declaration)) {
        return true;
    }
    if (kind == CXCursor_UnaryOperator && children.size() == 1 && rooted_in(children.front(), declaration)) {
        const enum CXUnaryOperatorKind op = clang_getCursorUnaryOperatorKind(root);
        if (op == CXUnaryOperator_PreInc || op == CXUnaryOperator_PostInc || op == CXUnaryOperator_PreDec ||
            op == CXUnaryOperator_PostDec || op == CXUnaryOperator_AddrOf) {
            return true;
        }
    }
    if ((kind == CXCursor_VarDecl || is_decomposition(root)) && writable(root)) {
        const CXCursor initializer = clang_Cursor_getVarDeclInitializer(root);
        if (clang_Cursor_isNull(initializer) == 0 && rooted_in(initializer, declaration)) {
            return true;
        }
    }
    // The elements a range `for` names by reference are those of its range.
    if (kind == CXCursor_CXXForRangeStmt &&
        std::ranges::any_of(children,
                            [&](CXCursor child) {
                                return (clang_getCursorKind(child) == CXCursor_VarDecl || is_decomposition(child)) &&
                                       writable(child);
                            }) &&
        std::ranges::any_of(operands_of(root), [&](CXCursor range) { return rooted_in(range, declaration); })) {
        return true;
    }
    if (kind == CXCursor_CallExpr) {
        const CXCursor callee = clang_getCursorReferenced(root);
        const std::vector<CXCursor> parameters = parameters_of(callee);
        // An operator's object is its first operand, and the arguments of its
        // own parameters follow it, a static operator's as well.
        const bool as_operator = called_as_operator(root, callee);
        const int skipped = as_operator || static_operator_form(root, callee) ? 1 : 0;
        const int count = clang_Cursor_getNumArguments(root) - skipped;
        const bool opaque = writes_unsafely(effects, callee);
        // A call through a pointer names no function whose parameters say how
        // its arguments are passed.
        const bool unresolved = clang_Cursor_getNumArguments(callee) < 0;
        for (int index = 0; index >= 0 && index < count; ++index) {
            const CXCursor argument = clang_Cursor_getArgument(root, static_cast<unsigned>(index + skipped));
            const auto position = static_cast<std::size_t>(index);
            const bool by_reference =
                unresolved ||
                (position < parameters.size() &&
                 (writable(parameters[position]) ||
                  (opaque && source::aliases_storage(passing_of(clang_getCursorType(parameters[position]))))));
            if (by_reference && rooted_in(argument, declaration)) {
                return true;
            }
        }
        // A member function called on the object may write it through `this`,
        // whatever its qualifiers: a `const` one may still write a `mutable`
        // member (SPEC.md CONTRACT-010). An operator is a member function
        // called on its first operand, `s = t` and `s += t` included, save a
        // library's `const` subscript, which leaves its object as it was.
        if (as_operator && rooted_in(clang_Cursor_getArgument(root, 0), declaration) &&
            !library_const_subscript(callee)) {
            return true;
        }
        if (has_implicit_object(callee) && !children.empty() &&
            clang_getCursorKind(children.front()) == CXCursor_MemberRefExpr) {
            const std::optional<CXCursor> object = accessed_object(children.front());
            if (!object.has_value() || (clang_Cursor_isNull(*object) == 0 && rooted_in(*object, declaration))) {
                return true;
            }
        }
    }
    return std::ranges::any_of(
        children, [&](CXCursor child) { return rebinds(child, declaration, effects, casting, depth + 1); });
}

} // namespace

// Whether code in `root` may change what `declaration` itself holds, now or
// later: by writing it or a member or element of it, by taking the address of
// any of those, by binding a reference to one that may be written through, by
// calling a member function on it, or by capturing it in a lambda. Reading it,
// passing it by value and reaching what it points to leave it as it was.
bool may_rebind(CXCursor root, CXCursor declaration, UnsafeEffects* effects) {
    return rebinds(root, declaration, effects, casts_away_const(root), 0);
}

bool constant_storage(const Local& entry) {
    const CXCursorKind kind = clang_getCursorKind(entry.declaration);
    if ((kind != CXCursor_VarDecl && kind != CXCursor_ParmDecl) || entry.is_deref() || entry.external ||
        entry.referent.has_value() || entry.formed_at.has_value() || entry.lifetime_anchor) {
        return false;
    }
    const CXType type = clang_getCanonicalType(clang_getCursorType(entry.declaration));
    return type.kind != CXType_LValueReference && type.kind != CXType_RValueReference && !grants_write(type);
}

// The places an unsafe block could have written: a pointee, the storage a
// reference parameter designates, and any local whose address this body
// takes or whose storage an unsafe block of this body names. The last set
// is the `escaped` one, which `extract_body` widens by `unsafe_storage_names`,
// because such a block may keep an address and write through it later
// (TRUST.md TCB-UNSAFE-002). Unsafe code a call ran on this path may have kept
// the address of what it was handed, which `kept` lists. A reference is
// followed to its storage.
std::vector<std::size_t> BodyLowering::unsafe_reach(const Locals& locals) const {
    std::vector<bool> reached(locals.size(), false);
    for (std::size_t index = 0; index < locals.size(); ++index) {
        const Local& entry = locals[index];
        if (entry.binder.has_value() || entry.fixes_indices) {
            continue;
        }
        const unsigned declared = clang_hashCursor(entry.declaration);
        const bool reachable =
            entry.is_deref() || entry.external || escaped.contains(declared) || locals.kept.objects.contains(declared);
        if (!reachable) {
            continue;
        }
        const std::size_t storage = entry.referent.value_or(index);
        if (storage < reached.size() && !locals[storage].binder.has_value()) {
            reached[storage] = true;
        }
    }
    // A place an unsafe block reaches gives it the address of the whole
    // object the place is part of, and pointer arithmetic from there is
    // valid C++ (TCB-UNSAFE-002): a view reached reaches the container it
    // views, and an element or member reached reaches every place of the
    // same object, the container itself included. This repeats until
    // nothing new is reached, since each step can lead to another.
    for (bool grew = true; grew;) {
        grew = false;
        const auto reach = [&](std::size_t target) {
            if (target < reached.size() && !reached[target] && !locals[target].binder.has_value()) {
                reached[target] = true;
                grew = true;
            }
        };
        for (std::size_t index = 0; index < locals.size(); ++index) {
            if (!reached[index]) {
                continue;
            }
            const Local& entry = locals[index];
            if (const std::optional<Local::Sequence>& held = entry.sequence;
                held.has_value() && held->views.has_value()) {
                reach(*held->views);
            }
            if (!entry.is_deref() && !entry.path.empty()) {
                for (std::size_t other = 0; other < locals.size(); ++other) {
                    if (!locals[other].referent.has_value() && !locals[other].is_deref() &&
                        clang_equalCursors(locals[other].declaration, entry.declaration) != 0) {
                        reach(other);
                    }
                }
            }
        }
    }
    // Of a container whose elements alone a call was handed, those: its length
    // and the storage it owns stay as they are.
    std::vector<std::size_t> found;
    for (std::size_t index = 0; index < reached.size(); ++index) {
        const Local& entry = locals[index];
        const bool lent =
            entry.formed_at.has_value() && locals.kept.elements.contains(clang_hashCursor(entry.declaration));
        if ((reached[index] || lent) && !entry.referent.has_value()) {
            found.push_back(index);
        }
    }
    return found;
}

// `rest` of a value of `type` nothing establishes, which a diagnostic names
// `spelling`, and `cause` why; `refused` says where one that cannot be formed was
// wanted.
std::optional<Expr> BodyLowering::with_unknown(const Type& type, const std::string& spelling,
                                               const std::string& refused, CXCursor at,
                                               const std::function<std::optional<Expr>(Expr)>& rest,
                                               const std::string& cause) {
    std::vector<UnknownVersion> leaves;
    std::expected<Expr, std::string> value = unknown_value(type, spelling, at, next_version, leaves, 0);
    if (!value) {
        return reject(refused + ": " + value.error());
    }
    std::optional<Expr> body = rest(std::move(*value));
    for (UnknownVersion& leaf : std::views::reverse(leaves)) {
        if (!body) {
            break;
        }
        Expr chosen;
        chosen.type = body->type;
        chosen.location = presumed_location(clang_getCursorLocation(at));
        leaf.operands.push_back(std::move(*body));
        if (!cause.empty()) {
            causes.emplace(leaf.version, cause);
        }
        chosen.node = std::move(leaf);
        body = std::move(chosen);
    }
    return body;
}

// An unsafe block on this path (SPEC.md 26, INTERACT-018, BOUNDARYEX-010).
//
// Its statements run as ordinary C++ and are not lowered: nothing they
// compute is known, and they establish no fact (UNSAFE-003, UNSAFE-005).
// Every place they could have written gets a version no earlier fact
// describes, which inherits nothing -- not even its declared refinement, since
// nothing charged the predicate at the block's writes (TRUST.md
// TCB-UNSAFE-003). From here on the path holds none of its contract's
// capabilities either. Control may also leave the block by a `return`, a
// `goto`, or a `break` or `continue` of an enclosing loop or switch, at a moment
// nothing checked chooses: each such exit is a path of its own, taken or not as
// an unknown condition says, that leaves from the block's end state. It owes
// what that jump owes anywhere, at values nothing establishes, and a value it
// returns is unknown within the function's result type (SPEC.md UNSAFE-005).
std::optional<Expr> BodyLowering::lower_unsafe(CXCursor block, CXCursor marker, const Continuation& next,
                                               const Locals& locals, unsigned depth) {
    const std::string name = take(clang_getCursorSpelling(marker));
    const source::SourceLocation where = presumed_location(clang_getCursorLocation(marker));
    const std::string at = where.file + ":" + std::to_string(where.line);
    std::vector<CXCursor> exits;
    if (const std::optional<std::string> refused = collect_exits(block, block, 0, 0, 0, exits)) {
        return reject("control leaves the unsafe block at " + at + " through " + *refused + ", which is not modeled");
    }
    // An exception leaving the block while a local whose destructor this body
    // runs is alive, inside a `try` block or out of a constructor is the
    // statement's exceptional continuation (unwinding.cpp). Where what the
    // constructor destroys then is not modeled, a `throw` there is refused, as
    // one the body states is (SPEC.md CLASS-004, CLASS-005, EXCEPT-001).
    if (unwinding.refusal.has_value()) {
        for (const Function::ExposedCall& site : unsafe_throwing({block}, false)) {
            if (site.construct == kThrowSite) {
                return reject("the unsafe block at " + at + " throws at line " + std::to_string(site.location.line) +
                              " in a constructor, which would destroy the bases and members it constructed, which is "
                              "not modeled: " +
                              *unwinding.refusal + " (SPEC.md CLASS-004, CLASS-020)");
            }
        }
    }
    for (Watch* watch : watches) {
        if (watch->active && !watch->unsafe.has_value()) {
            watch->unsafe = std::pair{name, where};
        }
    }
    // Proof syntax inside the block is refused where it is recognized; a
    // generated declaration found here anyway is never read as a statement.
    const auto generated_inside = [&] {
        std::pair<std::string, bool> found{invariant_prefix, false};
        clang_visitChildren(
            block,
            [](CXCursor cursor, CXCursor, CXClientData data) {
                auto& search = *static_cast<std::pair<std::string, bool>*>(data);
                const std::string spelled = take(clang_getCursorSpelling(cursor));
                if (clang_getCursorKind(cursor) == CXCursor_VarDecl && spelled.starts_with(search.first) &&
                    !spelled.starts_with(search.first + "unsafe_")) {
                    search.second = true;
                    return CXChildVisit_Break;
                }
                return CXChildVisit_Recurse;
            },
            &found);
        return found.second;
    };
    if (generated_inside()) {
        return reject("the unsafe block at " + at + " holds proof syntax, which no path of the body reaches");
    }

    Locals state = locals;
    const std::optional<std::vector<std::size_t>> changed = unsafe_effect(unsafe_block(marker), state);
    if (!changed.has_value()) {
        return std::nullopt;
    }
    consumed_unsafe.push_back(name);
    const auto leaving = [&](CXCursor exit) -> std::optional<Expr> {
        if (clang_getCursorKind(exit) != CXCursor_ReturnStmt) {
            return lower_statement(exit, next, state, depth + 1);
        }
        if (result_type.kind == TypeKind::Void) {
            return returning(void_value(exit), state, exit);
        }
        return with_unknown(result_type, "the value the unsafe block at " + at + " returns",
                            "a return from inside the unsafe block at " + at, exit,
                            [&](Expr returned) { return returning(std::move(returned), state, exit); });
    };
    std::optional<Expr> body = lower_statements(next, state, depth + 1);
    for (const CXCursor exit : std::views::reverse(exits)) {
        std::optional<Expr> left = body ? leaving(exit) : std::nullopt;
        if (!left) {
            body = std::nullopt;
            break;
        }
        const std::uint32_t version = next_version++;
        const source::SourceLocation from = presumed_location(clang_getCursorLocation(exit));
        Place taken = anonymous_place("whether control leaves the unsafe block at " + at + " at line " +
                                      std::to_string(from.line));
        Expr whether;
        whether.type = boolean_type();
        whether.location = from;
        whether.node = PlaceRef{version, taken};
        Expr branch;
        branch.type = body->type;
        branch.location = from;
        branch.node = Conditional{{std::move(whether), std::move(*left), std::move(*body)}};
        Expr chosen;
        chosen.type = branch.type;
        chosen.location = from;
        chosen.node = UnknownVersion{version, std::move(taken), boolean_type(), {std::move(branch)}};
        body = std::move(chosen);
    }
    if (!body) {
        return std::nullopt;
    }
    for (const std::size_t index : std::views::reverse(*changed)) {
        *body = unknown(state, index, std::move(*body), block);
    }
    Expr region;
    region.type = body->type;
    region.location = where;
    region.node = UnsafeRegion{name, {std::move(*body)}};
    return region;
}

} // namespace cppl::clangbridge::detail
