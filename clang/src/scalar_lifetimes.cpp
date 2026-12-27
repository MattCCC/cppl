#include "access.hpp"
#include "array_addresses.hpp"
#include "collect.hpp"
#include "continuation.hpp"
#include "cppl/clang/ast.hpp"
#include "cppl/source/representation.hpp"
#include "lowering.hpp"
#include "places.hpp"
#include "refinements.hpp"
#include "types.hpp"

#include <algorithm>
#include <clang-c/CXSourceLocation.h>
#include <clang-c/Index.h>
#include <cstddef>
#include <cstdint>
#include <optional>
#include <string>
#include <utility>
#include <vector>

// SPEC: EXPR-026 through EXPR-028, CONSTRUCT-075 through CONSTRUCT-077.
// RFC 0041. Decide confinement before introducing any allocation place.
namespace cppl::clangbridge::detail {
namespace {
using bridge::children_of;
using bridge::strip_parens;
using bridge::take;

bool integer(CXType type) {
    return type.kind >= CXType_Bool && type.kind <= CXType_Int128 && !clang_isVolatileQualifiedType(type);
}

// libclang exposes both array and scalar forms under one cursor kind.
// Accept an explicit scalar declarator only. No array bounds or placement
// arguments can be inferred from a pointer result type.
bool scalar_syntax(CXCursor cursor, bool placement) {
    CXTranslationUnit unit = clang_Cursor_getTranslationUnit(cursor);
    CXToken* tokens = nullptr;
    unsigned count = 0;
    clang_tokenize(unit, clang_getCursorExtent(cursor), &tokens, &count);
    struct TokenOwner {
        CXTranslationUnit unit;
        CXToken* tokens;
        unsigned count;
        ~TokenOwner() {
            clang_disposeTokens(unit, tokens, count);
        }
    } owner{unit, tokens, count};
    const auto at = [&](unsigned index) {
        return index < count ? take(clang_getTokenSpelling(unit, tokens[index])) : std::string{};
    };
    const auto matches = [&] {
        unsigned i = 0;
        const bool global = at(i) == "::";
        if (global)
            ++i;
        if (clang_getCursorKind(cursor) == CXCursor_CXXDeleteExpr)
            return count == i + 2 && at(i) == "delete" && clang_getTokenKind(tokens[i + 1]) == CXToken_Identifier;
        if (at(i++) != "new")
            return false;
        if (placement) {
            if (!global || count - i < 4 || at(i) != "(" || at(i + 1) != "&" ||
                clang_getTokenKind(tokens[i + 2]) != CXToken_Identifier || at(i + 3) != ")")
                return false;
            i += 4;
        }
        const unsigned first = i;
        while (i < count && i - first < 4 && clang_getTokenKind(tokens[i]) == CXToken_Keyword)
            ++i;
        return i > first && at(i) == "(" && at(count - 1) == ")";
    };
    return matches();
}

// Require the reserved, non-allocating global overload to be visible.
// Without it a variadic user overload could accept the same arguments.
bool standard_placement(CXCursor creation) {
    struct Search {
        std::size_t before;
        bool found;
    } search{physical_offset(creation), false};
    const bool complete = visit_declarations(
        nullptr, clang_Cursor_getTranslationUnit(creation),
        [](CXCursor item, CXCursor, CXClientData data) {
            if (clang_getCursorKind(item) == CXCursor_LinkageSpec)
                return CXChildVisit_Recurse;
            auto& state = *static_cast<Search*>(data);
            if (clang_getCursorKind(item) == CXCursor_FunctionDecl && clang_Cursor_getNumArguments(item) == 2 &&
                !clang_Cursor_isVariadic(item) && clang_Location_isInSystemHeader(clang_getCursorLocation(item)) &&
                physical_offset(item) < state.before && take(clang_getCursorSpelling(item)) == "operator new") {
                const auto type = clang_getCursorType(clang_Cursor_getArgument(item, 1));
                const auto pointed = clang_getPointeeType(type);
                if (type.kind == CXType_Pointer && pointed.kind == CXType_Void &&
                    !clang_isConstQualifiedType(pointed) && !clang_isVolatileQualifiedType(pointed)) {
                    state.found = true;
                    return CXChildVisit_Break;
                }
            }
            return CXChildVisit_Continue;
        },
        &search);
    return complete && search.found;
}

struct Position {
    CXCursor declaration;
    std::uint32_t index;
};

std::optional<std::uint32_t> literal_offset(CXCursor value) {
    if (clang_getCursorKind(strip_parens(value)) != CXCursor_IntegerLiteral)
        return std::nullopt;
    return constant_index_of(value);
}

// A single built-in addition. Preserve the original declaration, even
// when two different arrays have the same elements and extent.
std::optional<Position> position_of(CXCursor operand) {
    auto value = strip_parens(operand);
    std::uint32_t index = 0;
    if (clang_getCursorKind(value) == CXCursor_BinaryOperator &&
        clang_getCursorBinaryOperatorKind(value) == CXBinaryOperator_Add) {
        const auto parts = children_of(value);
        if (parts.size() != 2 || clang_getCursorType(value).kind != CXType_Pointer)
            return std::nullopt;
        const unsigned base = clang_getCursorType(parts.front()).kind == CXType_Pointer ? 0u : 1u;
        const auto offset = literal_offset(parts[1u - base]);
        if (!offset)
            return std::nullopt;
        index = *offset;
        value = strip_parens(parts[base]);
    }
    if (clang_getCursorKind(value) != CXCursor_DeclRefExpr)
        return std::nullopt;
    const auto declaration = clang_getCursorReferenced(value);
    if (clang_getCursorKind(declaration) != CXCursor_VarDecl || clang_Cursor_hasVarDeclGlobalStorage(declaration) ||
        clang_Cursor_hasAttrs(declaration))
        return std::nullopt;
    return Position{declaration, index};
}

std::optional<std::uint32_t> extent_of(CXCursor declaration) {
    const auto type = clang_getCursorType(declaration);
    if (type.kind != CXType_ConstantArray || !integer(clang_getArrayElementType(type)))
        return std::nullopt;
    const auto count = clang_getArraySize(type);
    if (count < 1 || count > static_cast<long long>(kMaxTrackedLeaves))
        return std::nullopt;
    return static_cast<std::uint32_t>(count);
}

std::optional<Position> array_source(CXCursor declaration) {
    const auto type = clang_getCursorType(declaration);
    if (type.kind != CXType_Pointer || clang_isVolatileQualifiedType(type) ||
        !clang_isConstQualifiedType(clang_getPointeeType(type)))
        return std::nullopt;
    const auto from = position_of(clang_Cursor_getVarDeclInitializer(declaration));
    if (!from)
        return std::nullopt;
    const auto extent = extent_of(from->declaration);
    if (!extent || from->index > *extent ||
        !clang_equalTypes(clang_getPointeeType(type),
                          clang_getArrayElementType(clang_getCursorType(from->declaration))))
        return std::nullopt;
    return from;
}

std::optional<std::size_t> element_at(const Locals& state, Position position) {
    const auto extent = extent_of(position.declaration);
    if (!extent || position.index >= *extent)
        return std::nullopt;
    const auto slot =
        bridge::find_binding(state, position.declaration, {PlaceStep{PlaceStep::Kind::Element, position.index}});
    if (!slot || state[*slot].external || !state[*slot].assigned || state[*slot].referent || state[*slot].is_deref())
        return std::nullopt;
    return slot;
}

std::optional<Position> array_base(const Locals& state, CXCursor handle) {
    const auto slot = bridge::find_binding(state, handle);
    if (!slot || !state[*slot].referent)
        return std::nullopt;
    const auto from = array_source(handle);
    if (!from || element_at(state, {from->declaration, 0}) != state[*slot].referent)
        return std::nullopt;
    return from;
}

std::optional<CXCursor> null_comparison(CXCursor cursor) {
    const auto op = clang_getCursorBinaryOperatorKind(cursor);
    if (op != CXBinaryOperator_EQ && op != CXBinaryOperator_NE)
        return std::nullopt;
    const auto parts = children_of(cursor);
    if (parts.size() != 2)
        return std::nullopt;
    const unsigned side = clang_getCursorKind(strip_parens(parts.front())) == CXCursor_CXXNullPtrLiteralExpr ? 1u : 0u;
    if (clang_getCursorKind(strip_parens(parts[1u - side])) != CXCursor_CXXNullPtrLiteralExpr)
        return std::nullopt;
    const auto value = strip_parens(parts[side]);
    if (clang_getCursorKind(value) != CXCursor_DeclRefExpr || clang_getCursorType(value).kind != CXType_Pointer)
        return std::nullopt;
    return clang_getCursorReferenced(value);
}

// Only direct dereferences read the current allocation or a confined
// local address. No expression here can store, return or pass an address.
bool scalar_expression(CXCursor cursor, CXCursor live, CXCursor expired, unsigned depth = 0, bool local = false) {
    if (depth >= kMaxExpressionDepth)
        return false;
    const auto kind = clang_getCursorKind(cursor);
    if (kind == CXCursor_DeclRefExpr) {
        const auto named = clang_getCursorReferenced(cursor);
        return !clang_equalCursors(named, expired) && integer(clang_getCursorType(named)) &&
               (clang_getCursorKind(named) == CXCursor_ParmDecl ||
                (clang_getCursorKind(named) == CXCursor_VarDecl && !clang_Cursor_hasVarDeclGlobalStorage(named)));
    }
    if (kind == CXCursor_IntegerLiteral || kind == CXCursor_CXXBoolLiteralExpr || kind == CXCursor_CharacterLiteral)
        return true;
    if (local && kind == CXCursor_BinaryOperator && null_comparison(cursor))
        return true;
    if (kind != CXCursor_UnaryOperator && kind != CXCursor_BinaryOperator &&
        (!local || kind != CXCursor_ConditionalOperator) && !bridge::enclosed_operand(cursor).has_value())
        return false;
    const auto parts = children_of(cursor);
    if (kind == CXCursor_UnaryOperator) {
        switch (clang_getCursorUnaryOperatorKind(cursor)) {
            case CXUnaryOperator_Deref: {
                if (local && parts.size() == 1) {
                    if (const auto position = position_of(parts.front());
                        position && array_source(position->declaration))
                        return true;
                }
                if (parts.size() != 1 || clang_getCursorKind(strip_parens(parts.front())) != CXCursor_DeclRefExpr)
                    return false;
                const auto handle = clang_getCursorReferenced(strip_parens(parts.front()));
                if (local)
                    return clang_getCursorKind(handle) == CXCursor_VarDecl &&
                           !clang_Cursor_hasVarDeclGlobalStorage(handle) &&
                           clang_getCursorType(handle).kind == CXType_Pointer;
                return !clang_Cursor_isNull(live) && clang_equalCursors(handle, live);
            }
            case CXUnaryOperator_Plus:
            case CXUnaryOperator_Minus:
            case CXUnaryOperator_Not:
            case CXUnaryOperator_LNot:
                break;
            default:
                return false;
        }
    }
    if (kind == CXCursor_BinaryOperator && clang_getCursorBinaryOperatorKind(cursor) == CXBinaryOperator_Assign)
        return false;
    return !parts.empty() && std::ranges::all_of(parts, [&](CXCursor part) {
        return scalar_expression(part, live, expired, depth + 1, local);
    });
}

// VERIFIED-037, STORAGE-003. Each copy must be initialized directly
// from a preceding local handle. Each root must be the address of an
// automatic scalar. No assignment to a pointer is admitted.
std::optional<CXCursor> local_source(CXCursor declaration) {
    const auto pointer = clang_getCursorType(declaration);
    if (pointer.kind != CXType_Pointer || clang_isVolatileQualifiedType(pointer))
        return std::nullopt;
    const auto target = clang_getPointeeType(pointer);
    if (!integer(target))
        return std::nullopt;
    auto value = strip_parens(clang_Cursor_getVarDeclInitializer(declaration));
    const bool address = clang_getCursorKind(value) == CXCursor_UnaryOperator &&
                         clang_getCursorUnaryOperatorKind(value) == CXUnaryOperator_AddrOf;
    if (address) {
        const auto parts = children_of(value);
        if (parts.size() != 1)
            return std::nullopt;
        value = strip_parens(parts.front());
    }
    if (clang_getCursorKind(value) != CXCursor_DeclRefExpr)
        return std::nullopt;
    const auto source = clang_getCursorReferenced(value);
    const auto type = clang_getCursorType(source);
    if (clang_getCursorKind(source) != CXCursor_VarDecl || clang_Cursor_hasVarDeclGlobalStorage(source) ||
        clang_Cursor_hasAttrs(source) || clang_isVolatileQualifiedType(type) ||
        (!address && type.kind != CXType_Pointer))
        return std::nullopt;
    const auto element = address ? type : clang_getPointeeType(type);
    if (!integer(element) || (clang_isConstQualifiedType(element) && !clang_isConstQualifiedType(target)) ||
        !clang_equalTypes(clang_getUnqualifiedType(element), clang_getUnqualifiedType(target)))
        return std::nullopt;
    return source;
}

bool confined_block(const std::vector<CXCursor>& statements, unsigned depth, std::size_t& budget, bool& found) {
    if (depth >= kMaxExpressionDepth || statements.size() > budget)
        return false;
    budget -= statements.size();
    const auto scalar = [](CXCursor x) {
        return scalar_expression(x, clang_getNullCursor(), clang_getNullCursor(), 0, true);
    };
    for (const auto statement : statements) {
        const auto kind = clang_getCursorKind(statement);
        const auto parts = children_of(statement);
        if (kind == CXCursor_CompoundStmt) {
            if (!confined_block(parts, depth + 1, budget, found))
                return false;
        } else if (kind == CXCursor_DeclStmt && parts.size() == 1 &&
                   clang_getCursorKind(parts.front()) == CXCursor_VarDecl) {
            const auto variable = parts.front();
            if (clang_Cursor_hasVarDeclGlobalStorage(variable) || clang_Cursor_hasAttrs(variable))
                return false;
            if (integer(clang_getCursorType(variable))) {
                if (!scalar(clang_Cursor_getVarDeclInitializer(variable)))
                    return false;
            } else if (extent_of(variable)) {
                const auto init = clang_Cursor_getVarDeclInitializer(variable);
                if (clang_getCursorKind(init) != CXCursor_InitListExpr ||
                    !std::ranges::all_of(children_of(init), scalar))
                    return false;
            } else if (local_source(variable) || array_source(variable)) {
                found = true;
            } else {
                return false;
            }
        } else if (kind == CXCursor_BinaryOperator &&
                   clang_getCursorBinaryOperatorKind(statement) == CXBinaryOperator_Assign) {
            if (parts.size() != 2 || !scalar(parts.front()) || !scalar(parts.back()))
                return false;
        } else if (kind != CXCursor_ReturnStmt || parts.size() != 1 || !scalar(parts.front())) {
            return false;
        }
    }
    return true;
}

// A scalar initializer must explicitly supply the stored type. No default
// initialization, constructor, array extent or refinement can be hidden.
std::optional<CXCursor> scalar_initializer(CXCursor creation, CXCursor expired) {
    const bool placement = !clang_Cursor_isNull(expired);
    if (clang_getCursorKind(creation) != CXCursor_CXXNewExpr || !scalar_syntax(creation, placement))
        return std::nullopt;
    const auto parts = children_of(creation);
    const auto element = clang_getPointeeType(clang_getCursorType(creation));
    if (parts.size() != (placement ? 2u : 1u) || !integer(element) || clang_isConstQualifiedType(element) ||
        !clang_equalTypes(element, clang_getCursorType(parts.back())) ||
        !scalar_expression(parts.back(), clang_getNullCursor(), expired))
        return std::nullopt;
    return parts.back();
}

std::optional<CXCursor> replacement(CXCursor creation) {
    const auto parts = children_of(creation);
    if (parts.size() != 2 || clang_getPointeeType(clang_getCursorType(parts.front())).kind != CXType_Void)
        return std::nullopt;
    const auto address = strip_parens(parts.front());
    const auto operands = children_of(address);
    if (clang_getCursorKind(address) != CXCursor_UnaryOperator ||
        clang_getCursorUnaryOperatorKind(address) != CXUnaryOperator_AddrOf || operands.size() != 1 ||
        clang_getCursorKind(operands.front()) != CXCursor_DeclRefExpr)
        return std::nullopt;
    const auto object = clang_getCursorReferenced(operands.front());
    const auto type = clang_getCursorType(object);
    if (clang_getCursorKind(object) != CXCursor_VarDecl || clang_Cursor_hasVarDeclGlobalStorage(object) ||
        !integer(type) || clang_isConstQualifiedType(type) ||
        !clang_equalTypes(type, clang_getPointeeType(clang_getCursorType(creation))))
        return std::nullopt;
    return object;
}

CXCursor deleted_handle(CXCursor statement) {
    const auto parts = children_of(statement);
    if (parts.size() != 1 || clang_getCursorKind(strip_parens(parts.front())) != CXCursor_DeclRefExpr ||
        !scalar_syntax(statement, false))
        return clang_getNullCursor();
    return clang_getCursorReferenced(strip_parens(parts.front()));
}
} // namespace

bool BodyLowering::closed_scalar_lifetimes(const std::vector<CXCursor>& statements) const {
    if (statements.empty() || statements.size() > kMaxTrackedLeaves ||
        !std::ranges::all_of(parameters, [](CXCursor p) { return integer(clang_getCursorType(p)); }))
        return false;
    if (std::ranges::none_of(statements, [](CXCursor statement) {
            const auto kind = clang_getCursorKind(statement);
            return kind == CXCursor_CXXNewExpr || kind == CXCursor_CXXDeleteExpr;
        })) {
        if (std::ranges::none_of(statements, [](CXCursor statement) {
                const auto kind = clang_getCursorKind(statement);
                if (kind != CXCursor_DeclStmt)
                    return kind == CXCursor_CompoundStmt;
                const auto group = children_of(statement);
                return group.size() == 1 && clang_getCursorType(group.front()).kind == CXType_Pointer;
            }))
            return false;
        bool addressed = false;
        std::size_t budget = kMaxTrackedLeaves;
        return confined_block(statements, 0, budget, addressed) && addressed;
    }
    const auto none = clang_getNullCursor();
    CXCursor live = none;
    bool found = false;
    for (const auto statement : statements) {
        const auto kind = clang_getCursorKind(statement);
        if (kind == CXCursor_DeclStmt) {
            const auto group = children_of(statement);
            if (group.size() != 1 || clang_getCursorKind(group.front()) != CXCursor_VarDecl)
                return false;
            const auto variable = group.front();
            if (clang_Cursor_hasVarDeclGlobalStorage(variable) || clang_Cursor_hasAttrs(variable))
                return false;
            const auto type = clang_getCursorType(variable);
            const auto init = clang_Cursor_getVarDeclInitializer(variable);
            if (type.kind == CXType_Pointer) {
                if (!clang_Cursor_isNull(live) || clang_isVolatileQualifiedType(type) ||
                    !clang_equalTypes(clang_getUnqualifiedType(type), clang_getCursorType(init)) ||
                    !scalar_initializer(init, none))
                    return false;
                live = variable;
                found = true;
            } else if (!integer(type) || !scalar_expression(init, live, none)) {
                return false;
            }
        } else if (kind == CXCursor_CXXDeleteExpr) {
            if (clang_Cursor_isNull(live) || !clang_equalCursors(deleted_handle(statement), live))
                return false;
            live = none;
        } else if (kind == CXCursor_CXXNewExpr) {
            const auto target = replacement(statement);
            if (!target || !scalar_initializer(statement, *target) || !standard_placement(statement))
                return false;
            found = true;
        } else if (kind == CXCursor_BinaryOperator &&
                   clang_getCursorBinaryOperatorKind(statement) == CXBinaryOperator_Assign) {
            const auto parts = children_of(statement);
            if (parts.size() != 2 || !scalar_expression(parts.front(), live, none) ||
                !scalar_expression(parts.back(), live, none))
                return false;
        } else if (kind == CXCursor_ReturnStmt && clang_equalCursors(statement, statements.back())) {
            const auto parts = children_of(statement);
            if (parts.size() != 1 || !scalar_expression(parts.front(), live, none))
                return false;
        } else {
            return false;
        }
    }
    return found && clang_Cursor_isNull(live);
}

static std::optional<std::size_t> owned_scalar(const Locals& state, CXCursor declaration) {
    for (std::size_t index = 0; index < state.size(); ++index) {
        const auto& owner = state[index].owner;
        if (owner && owner->family == source::RepresentationKind::Pointer && owner->allocation == index &&
            clang_equalCursors(owner->handle, declaration))
            return index;
    }
    return std::nullopt;
}

std::optional<std::size_t> bridge::local_scalar_target(const Locals& state, CXCursor declaration) {
    if (clang_getCursorKind(declaration) == CXCursor_VarDecl &&
        clang_getCursorType(declaration).kind == CXType_Pointer) {
        if (const auto slot = bridge::find_binding(state, declaration)) {
            const auto root = state[*slot].referent;
            if (root && *root < *slot && !state[*root].destroyed && state[*root].assigned && !state[*root].external &&
                !state[*root].referent && state[*root].path.empty())
                return root;
        }
    }
    return owned_scalar(state, declaration);
}

std::optional<std::size_t> local_array_element(CXCursor cursor, const Locals& state) {
    if (clang_getCursorKind(cursor) != CXCursor_UnaryOperator ||
        clang_getCursorUnaryOperatorKind(cursor) != CXUnaryOperator_Deref)
        return std::nullopt;
    const auto parts = children_of(cursor);
    const auto step = parts.size() == 1 ? position_of(parts.front()) : std::nullopt;
    if (!step || step->index > kMaxTrackedLeaves)
        return std::nullopt;
    const auto base = array_base(state, step->declaration);
    if (!base)
        return std::nullopt;
    return element_at(state, {base->declaration, base->index + step->index});
}

std::optional<Expr> local_address_observation(CXCursor cursor, const Locals& state) {
    if (clang_getCursorKind(cursor) != CXCursor_BinaryOperator)
        return std::nullopt;
    const auto op = clang_getCursorBinaryOperatorKind(cursor);
    if (const auto name = null_comparison(cursor); name && array_base(state, *name))
        return boolean_literal(op == CXBinaryOperator_NE, cursor);
    const auto parts = children_of(cursor);
    if (parts.size() != 2 || clang_getCursorType(parts.front()).kind != CXType_Pointer)
        return std::nullopt;
    const auto address = [&](CXCursor operand) -> std::optional<Position> {
        const auto value = strip_parens(operand);
        if (clang_getCursorKind(value) != CXCursor_UnaryOperator ||
            clang_getCursorUnaryOperatorKind(value) != CXUnaryOperator_AddrOf)
            return std::nullopt;
        const auto args = children_of(value);
        if (args.size() != 1)
            return std::nullopt;
        const auto target = strip_parens(args.front());
        if (clang_getCursorKind(target) == CXCursor_ArraySubscriptExpr) {
            const auto pair = children_of(target);
            if (pair.size() != 2 || clang_getCursorKind(strip_parens(pair.front())) != CXCursor_DeclRefExpr)
                return std::nullopt;
            const auto base = position_of(pair.front());
            const auto index = literal_offset(pair.back());
            if (!base || !index || !element_at(state, {base->declaration, *index}))
                return std::nullopt;
            return Position{base->declaration, *index};
        }
        if (clang_getCursorKind(target) != CXCursor_DeclRefExpr)
            return std::nullopt;
        const auto local = position_of(target);
        if (!local || !integer(clang_getCursorType(local->declaration)))
            return std::nullopt;
        const auto slot = bridge::find_binding(state, local->declaration);
        if (!slot || state[*slot].external || state[*slot].referent || !state[*slot].assigned)
            return std::nullopt;
        return local;
    };
    const auto a = address(parts.front());
    const auto b = address(parts.back());
    if (!a || !b)
        return std::nullopt;
    const bool same = clang_equalCursors(a->declaration, b->declaration);
    if (op == CXBinaryOperator_EQ || op == CXBinaryOperator_NE)
        return boolean_literal((same && a->index == b->index) == (op == CXBinaryOperator_EQ), cursor);
    if (!same)
        return std::nullopt;
    if (op == CXBinaryOperator_Sub) {
        Expr distance;
        distance.type = convert_type(clang_getCursorType(cursor));
        if (!distance.type.is_signed || distance.type.width < 16)
            return std::nullopt;
        distance.location = bridge::presumed_location(clang_getCursorLocation(cursor));
        distance.node = IntLiteral{static_cast<std::int64_t>(a->index) - static_cast<std::int64_t>(b->index)};
        return distance;
    }
    if (op == CXBinaryOperator_LT || op == CXBinaryOperator_LE || op == CXBinaryOperator_GT ||
        op == CXBinaryOperator_GE)
        return boolean_literal(op == CXBinaryOperator_LT   ? a->index < b->index
                               : op == CXBinaryOperator_LE ? a->index <= b->index
                               : op == CXBinaryOperator_GT ? a->index > b->index
                                                           : a->index >= b->index,
                               cursor);
    return std::nullopt;
}

std::optional<Expr> BodyLowering::allocate_scalar(CXCursor declaration, const Locals& locals, const Branch& rest) {
    if (const auto array = array_source(declaration)) {
        const auto first = element_at(locals, {array->declaration, 0});
        if (!first)
            return reject("an array address requires live local storage (SPEC.md DEFINEDBEHAVIOR-007)");
        Locals state = locals;
        // The binding identifies the array at element zero. Its displacement
        // is fixed by the initializer and checked again at every access.
        state.push_back(Local{.declaration = declaration,
                              .type = locals[*first].type,
                              .referent = first,
                              .spelling = take(clang_getCursorSpelling(declaration))});
        return rest(state);
    }
    if (const auto source = local_source(declaration)) {
        const bool copy = clang_getCursorType(*source).kind == CXType_Pointer;
        const auto root = copy ? bridge::local_scalar_target(locals, *source) : bridge::find_binding(locals, *source);
        if (!root || locals[*root].destroyed || !locals[*root].assigned || locals[*root].external ||
            locals[*root].referent || locals[*root].owner || !locals[*root].path.empty() ||
            !locals[*root].type.refinements.empty() ||
            clang_getCursorKind(locals[*root].declaration) != CXCursor_VarDecl)
            return reject("a local address requires a live initialized scalar (SPEC.md VERIFIED-037)");
        Locals state = locals;
        state.push_back(Local{.declaration = declaration,
                              .type = locals[*root].type,
                              .referent = root,
                              .spelling = take(clang_getCursorSpelling(declaration))});
        return rest(state);
    }
    const auto creation = clang_Cursor_getVarDeclInitializer(declaration);
    const auto initializer = scalar_initializer(creation, clang_getNullCursor());
    if (!initializer)
        return reject("scalar allocation requires a checked initializer (SPEC.md EXPR-026)");
    const auto element = convert_type(clang_getPointeeType(clang_getCursorType(creation)));
    Locals state = locals;
    std::vector<std::size_t> invalidated;
    auto given = evaluate(*initializer, state, invalidated);
    if (!given || !invalidated.empty() || !bridge::same_modeled_value(element, given->type))
        return reject("the allocation initializer does not establish a scalar value (SPEC.md EXPR-026)");
    const auto version = next_version++;
    const auto allocation = state.size();
    state.push_back(Local{.declaration = creation,
                          .version = version,
                          .type = element,
                          .owner = Local::Owner{declaration, source::RepresentationKind::Pointer, allocation},
                          .spelling = "allocation of " + take(clang_getCursorSpelling(declaration))});
    auto body = rest(state);
    if (!body)
        return std::nullopt;
    return bind(version, bridge::place_of(state, allocation), std::move(*given), std::move(*body), creation, element);
}

std::optional<Expr> BodyLowering::lifetime_statement(CXCursor statement, const Continuation& next, const Locals& locals,
                                                     unsigned depth) {
    if (clang_getCursorKind(statement) == CXCursor_CXXDeleteExpr) {
        const auto allocation = owned_scalar(locals, deleted_handle(statement));
        if (!allocation)
            return reject("delete requires the live scalar owner (SPEC.md DEFINEDBEHAVIOR-015)");
        Locals state = locals;
        state[*allocation].owner.reset();
        return lower_statements(next, state, depth + 1);
    }
    const auto object = replacement(statement);
    if (!object)
        return reject("placement requires a complete automatic object (SPEC.md CONSTRUCT-077)");
    const auto target = bridge::find_binding(locals, *object);
    const auto initializer = scalar_initializer(statement, *object);
    if (!target || !initializer || !locals[*target].type.refinements.empty())
        return reject("placement requires a fresh value independent of the expired object (SPEC.md EXPR-026)");
    return assignment_operand(*initializer, locals, [&](const Locals& state, Expr value) {
        return write(*target, std::move(value), statement, next, state, depth);
    });
}
} // namespace cppl::clangbridge::detail
