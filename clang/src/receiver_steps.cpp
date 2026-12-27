#include "receiver_steps.hpp"

#include "access.hpp"
#include "call_objects.hpp"
#include "cppl/clang/ast.hpp"
#include "lowering.hpp"
#include "object_parts.hpp"
#include "places.hpp"
#include "refinements.hpp"
#include "signature.hpp"
#include "statements.hpp"

#include <algorithm>
#include <clang-c/CXSourceLocation.h>
#include <clang-c/Index.h>
#include <cstddef>
#include <functional>
#include <optional>
#include <string>
#include <utility>
#include <variant>
#include <vector>

namespace cppl::clangbridge::detail {
namespace {
using bridge::children_of;
using bridge::strip_parens;

bool integer(CXType type) {
    return type.kind >= CXType_Bool && type.kind <= CXType_Int128 && !clang_isVolatileQualifiedType(type);
}

// No earlier return, replacement, call, escaping address or scope exit
// may change which object is designated at the final return.
bool direct_update(CXCursor expression) {
    const auto parts = children_of(expression);
    if (clang_getCursorKind(expression) == CXCursor_UnaryOperator) {
        const auto op = clang_getCursorUnaryOperatorKind(expression);
        if (parts.size() != 1 || (op != CXUnaryOperator_PreInc && op != CXUnaryOperator_PreDec &&
                                  op != CXUnaryOperator_PostInc && op != CXUnaryOperator_PostDec))
            return false;
    } else {
        if (clang_getCursorKind(expression) != CXCursor_CompoundAssignOperator || parts.size() != 2)
            return false;
        const auto arg = strip_parens(parts.back());
        if (clang_getCursorKind(arg) != CXCursor_IntegerLiteral &&
            (clang_getCursorKind(arg) != CXCursor_DeclRefExpr ||
             clang_getCursorKind(clang_getCursorReferenced(arg)) != CXCursor_ParmDecl))
            return false;
    }
    const auto member = strip_parens(parts.front());
    if (clang_getCursorKind(member) != CXCursor_MemberRefExpr ||
        clang_getCursorKind(clang_getCursorReferenced(member)) != CXCursor_FieldDecl)
        return false;
    const auto base = children_of(member);
    return base.empty() ||
           (base.size() == 1 && clang_getCursorKind(strip_parens(base.front())) == CXCursor_CXXThisExpr);
}

std::optional<CXCursor> subject(CXCursor call, CXCursor callee) {
    if (operator_form(call, callee)) {
        const auto name = bridge::take(clang_getCursorSpelling(callee));
        if (name != "operator++" && name != "operator--" && name != "operator+=" && name != "operator-=" &&
            name != "operator*=" && name != "operator/=" && name != "operator%=")
            return std::nullopt;
        return clang_Cursor_getArgument(call, 0);
    }
    const auto operands = children_of(call);
    if (operands.empty() || clang_getCursorKind(operands.front()) != CXCursor_MemberRefExpr)
        return std::nullopt;
    return accessed_object(operands.front());
}
} // namespace

// CONTRACTCOMP-012. Establish the identity at the definition. Only an
// in-class definition returning the very same nonvolatile receiver
// through the built-in dereference qualifies. The ordinary verifier
// still checks all updates, their definedness and the postcondition.
bool returns_receiver(CXCursor definition) {
    if (clang_getCursorKind(definition) != CXCursor_CXXMethod || !clang_isCursorDefinition(definition) ||
        !clang_Location_isFromMainFile(clang_getCursorLocation(definition)) || clang_CXXMethod_isVirtual(definition) ||
        clang_CXXMethod_isStatic(definition) || clang_CXXMethod_isConst(definition) ||
        clang_Cursor_isVariadic(definition) || clang_Cursor_hasAttrs(definition) ||
        !clang_Cursor_isNull(clang_getSpecializedCursorTemplate(definition)))
        return false;
    const auto record = clang_getCursorSemanticParent(definition);
    const auto type = clang_getCanonicalType(clang_getCursorType(record));
    const auto ref = clang_getCanonicalType(clang_getCursorResultType(definition));
    if (clang_getCursorKind(record) != CXCursor_StructDecl || library_record(record) ||
        !clang_equalCursors(record, clang_getCursorLexicalParent(definition)) || clang_Cursor_hasAttrs(record) ||
        ref.kind != CXType_LValueReference || !clang_equalTypes(clang_getPointeeType(ref), type))
        return false;
    const auto fields = parts_of(type);
    if (fields.empty() || !std::ranges::all_of(fields, [](CXCursor field) {
            return clang_getCursorKind(field) == CXCursor_FieldDecl && !clang_Cursor_hasAttrs(field) &&
                   !clang_Cursor_isBitField(field) && integer(clang_getCursorType(field));
        }))
        return false;
    const int count = clang_Cursor_getNumArguments(definition);
    if (count < 0)
        return false;
    for (unsigned i = 0; i < static_cast<unsigned>(count); ++i)
        if (!integer(clang_getCursorType(clang_Cursor_getArgument(definition, i))))
            return false;
    const auto children = children_of(definition);
    if (children.empty() || clang_getCursorKind(children.back()) != CXCursor_CompoundStmt)
        return false;
    auto body = children_of(children.back());
    if (body.empty() || clang_getCursorKind(body.back()) != CXCursor_ReturnStmt)
        return false;
    const auto returned = children_of(body.back());
    body.pop_back();
    if (returned.size() != 1 || !std::ranges::all_of(body, direct_update))
        return false;
    const auto value = strip_parens(returned.front());
    if (clang_getCursorKind(value) != CXCursor_UnaryOperator ||
        clang_getCursorUnaryOperatorKind(value) != CXUnaryOperator_Deref)
        return false;
    const auto operand = children_of(value);
    return operand.size() == 1 && clang_getCursorKind(strip_parens(operand.front())) == CXCursor_CXXThisExpr;
}

// A receiver is retained only for an immediate chain on a named
// automatic object. All arguments are literal so no sibling evaluation
// can see an intermediate write. No caller can retain an alias merely
// by supplying an imported summary with an equal result value.
std::optional<ReceiverSteps> receiver_steps(CXCursor expression, const BodyLowering& lowering, bool project) {
    const auto& signature = lowering.signature;
    if (!signature.verified || signature.clause || !signature.cxx17_or_later)
        return std::nullopt;
    ReceiverSteps chain;
    auto call = strip_parens(expression);
    if (project) {
        if (clang_getCursorKind(call) != CXCursor_MemberRefExpr)
            return std::nullopt;
        const auto field = clang_getCursorReferenced(call);
        const auto parts = children_of(call);
        if (parts.size() != 1 || clang_getCursorKind(field) != CXCursor_FieldDecl ||
            !clang_equalTypes(clang_getCursorType(expression), clang_getCursorType(field)))
            return std::nullopt;
        chain.field = field_index_of(field, parts.front());
        if (!chain.field)
            return std::nullopt;
        call = strip_parens(parts.front());
    }
    const auto type = clang_getCanonicalType(clang_getCursorType(call));
    while (clang_getCursorKind(call) == CXCursor_CallExpr) {
        const auto callee = clang_getCursorReferenced(call);
        const auto definition = clang_getCursorDefinition(callee);
        if (chain.calls.size() >= kMaxExpressionDepth || chosen_for(lowering.chosen_arms, call) ||
            !returns_receiver(definition) || !std::ranges::contains(*signature.verified, physical_offset(definition)) ||
            !clang_equalTypes(type, clang_getCanonicalType(clang_getCursorType(call))))
            return std::nullopt;
        const int count = call_argument_count(call, callee);
        if (count < 0 || count != clang_Cursor_getNumArguments(definition))
            return std::nullopt;
        for (unsigned i = 0; i < static_cast<unsigned>(count); ++i)
            if (clang_getCursorKind(strip_parens(call_argument(call, callee, i))) != CXCursor_IntegerLiteral)
                return std::nullopt;
        auto base = subject(call, callee);
        if (!base)
            return std::nullopt;
        chain.calls.push_back(call);
        call = strip_parens(*base);
    }
    if (chain.calls.empty() || clang_getCursorKind(call) != CXCursor_DeclRefExpr ||
        !clang_equalTypes(type, clang_getCanonicalType(clang_getCursorType(call))))
        return std::nullopt;
    const auto root = clang_getCursorReferenced(call);
    if (clang_getCursorKind(root) != CXCursor_VarDecl || clang_Cursor_hasVarDeclGlobalStorage(root) ||
        !clang_equalTypes(type, clang_getCanonicalType(clang_getCursorType(root))))
        return std::nullopt;
    const auto access = resolve_access(call);
    if (!access || !access->path.empty() || access->dereferenced || !clang_equalCursors(root, access->declaration))
        return std::nullopt;
    chain.root.declaration = root;
    chain.root.access = *access;
    std::ranges::reverse(chain.calls);
    return chain;
}

std::optional<Expr> ReceiverSteps::run(BodyLowering& lowering, const Locals& locals,
                                       const std::function<std::optional<Expr>(const Locals&)>& finish) const {
    const auto step = [&](auto&& self, std::size_t index, const Locals& before) -> std::optional<Expr> {
        if (index == calls.size())
            return finish(before);
        const auto call = calls[index];
        return lowering.forming(call, [&]() -> std::optional<Expr> {
            Locals state = before;
            std::vector<std::size_t> changed;
            auto value = lowering.evaluate(call, state, changed, &root);
            if (!value)
                return std::nullopt;
            if (!std::holds_alternative<Call>(value->node))
                return lowering.reject("a receiver reference requires the original verified call");
            return lowering.sequence_evaluated(
                call, std::move(*value), BodyLowering::anonymous_place("receiver call"), state, changed,
                [&](const Locals& after, const Expr&) { return self(self, index + 1, after); });
        });
    };
    return step(step, 0, locals);
}

std::optional<Expr> ReceiverSteps::return_field(BodyLowering& lowering, const Locals& locals, CXCursor value,
                                                CXCursor statement) const {
    if (!field)
        return lowering.reject("a receiver projection requires a resolved field (SPEC.md CONTRACTCOMP-012)");
    const auto place = object_place(locals, lowering.signature, root, {PlaceStep{PlaceStep::Kind::Field, *field}});
    if (!place || !locals[*place].assigned || locals[*place].destroyed)
        return lowering.reject("a returned receiver field has no live initialized place (SPEC.md CONTRACTCOMP-012)");
    return lowering.give_back(read_place(locals, *place, value), locals, statement);
}

} // namespace cppl::clangbridge::detail
