#include "call_objects.hpp"

#include "access.hpp"
#include "bit_fields.hpp"
#include "constructors.hpp"
#include "cppl/clang/ast.hpp"
#include "cppl/source/location.hpp"
#include "cppl/source/storage.hpp"
#include "implementation_entities.hpp"
#include "places.hpp"
#include "refinements.hpp"
#include "signature.hpp"
#include "types.hpp"

#include <algorithm>
#include <clang-c/CXSourceLocation.h>
#include <clang-c/Index.h>
#include <cstddef>
#include <cstdint>
#include <expected>
#include <optional>
#include <string>
#include <utility>
#include <variant>
#include <vector>

// The object a member function call is made on (SPEC.md CLASS-011): which
// expression designates it, whether it forms a new value, the place the caller
// can name it by, and what the call passes for each place of the callee's
// implicit object.
namespace cppl::clangbridge::detail {

using bridge::children_of;
using bridge::presumed_location;
using bridge::record_fields;
using bridge::record_has_base;
using bridge::strip_parens;
using bridge::take;

// CONTRACTCOMP-012, EDGECASE-005. The contract observes the value of
// the returned place at exit. Establish identity separately from that
// equality. No conversion or materialized temporary can supply the place.
bool returns_const_parameter(CXCursor definition) {
    if (clang_getCursorKind(definition) != CXCursor_FunctionDecl || !clang_isCursorDefinition(definition) ||
        !clang_Location_isFromMainFile(clang_getCursorLocation(definition)) ||
        clang_Cursor_getNumArguments(definition) != 1 || clang_Cursor_isVariadic(definition) ||
        !clang_Cursor_isNull(clang_getSpecializedCursorTemplate(definition)))
        return false;
    const auto result = clang_getCanonicalType(clang_getCursorResultType(definition));
    if (result.kind != CXType_LValueReference)
        return false;
    const auto scalar = clang_getPointeeType(result);
    const auto parameter = clang_Cursor_getArgument(definition, 0);
    if (scalar.kind < CXType_Bool || scalar.kind > CXType_Int128 || !clang_isConstQualifiedType(scalar) ||
        clang_isVolatileQualifiedType(scalar) ||
        !clang_equalTypes(result, clang_getCanonicalType(clang_getCursorType(parameter))))
        return false;
    const auto parts = children_of(definition);
    if (parts.empty() || clang_getCursorKind(parts.back()) != CXCursor_CompoundStmt)
        return false;
    const auto body = children_of(parts.back());
    if (body.size() != 1 || clang_getCursorKind(body.front()) != CXCursor_ReturnStmt)
        return false;
    const auto operands = children_of(body.front());
    if (operands.size() != 1)
        return false;
    const auto value = strip_parens(operands.front());
    return clang_getCursorKind(value) == CXCursor_DeclRefExpr &&
           clang_equalCursors(clang_getCursorReferenced(value), parameter);
}

std::optional<std::size_t> returned_parameter_place(CXCursor initializer, CXType destination, const Locals& locals,
                                                    const Signature& signature) {
    const auto call = strip_parens(initializer);
    if (!signature.verified || clang_getCursorKind(call) != CXCursor_CallExpr ||
        clang_Cursor_getNumArguments(call) != 1)
        return std::nullopt;
    const auto callee = clang_getCursorReferenced(call);
    const auto definition = clang_getCursorDefinition(callee);
    // The exported postcondition alone cannot promise identity. Require
    // this exact local definition whenever a caller retains the alias.
    if (clang_getCursorLinkage(callee) != CXLinkage_Internal || !returns_const_parameter(definition) ||
        !std::ranges::contains(*signature.verified, physical_offset(definition)))
        return std::nullopt;
    const auto result = clang_getCanonicalType(clang_getCursorResultType(definition));
    const auto value = strip_parens(clang_Cursor_getArgument(call, 0));
    if (!clang_equalTypes(destination, result) || clang_getCursorKind(value) != CXCursor_DeclRefExpr)
        return std::nullopt;
    const auto local = clang_getCursorReferenced(value);
    const auto type = clang_getCanonicalType(clang_getCursorType(local));
    if (clang_getCursorKind(local) != CXCursor_VarDecl || clang_Cursor_hasVarDeclGlobalStorage(local) ||
        clang_isVolatileQualifiedType(type) ||
        !clang_equalTypes(clang_getUnqualifiedType(type), clang_getUnqualifiedType(clang_getPointeeType(result))))
        return std::nullopt;
    const auto slot = find_local(locals, local);
    if (!slot || !locals[*slot].assigned || locals[*slot].external || locals[*slot].is_deref() ||
        !clang_equalCursors(locals[*slot].declaration, local))
        return std::nullopt;
    return slot;
}

// SPEC: CLASS-007, DEFINEDBEHAVIOR-023, CONSTRUCT-013, CONSTRUCT-022,
// CONSTRUCT-060, CONSTRUCT-110. Only direct function decay and built-in &
// establish identity. Restrict the signature to integer values so no alias,
// receiver or lifetime effect can be hidden from the storage scans.
std::optional<CXCursor> fixed_function_target(CXCursor declaration) {
    if (clang_getCursorKind(declaration) != CXCursor_VarDecl ||
        clang_getCursorKind(clang_getCursorSemanticParent(declaration)) != CXCursor_FunctionDecl ||
        clang_Cursor_getStorageClass(declaration) != CX_SC_None || clang_getCursorTLSKind(declaration) != CXTLS_None ||
        clang_Cursor_hasAttrs(declaration) != 0)
        return std::nullopt;
    const CXType pointer = clang_getCanonicalType(clang_getCursorType(declaration));
    if (pointer.kind != CXType_Pointer || !clang_isConstQualifiedType(pointer) ||
        clang_isVolatileQualifiedType(pointer))
        return std::nullopt;
    const CXType function = clang_getPointeeType(pointer);
    if (function.kind != CXType_FunctionProto || clang_isFunctionTypeVariadic(function))
        return std::nullopt;
    CXCursor source = strip_parens(clang_Cursor_getVarDeclInitializer(declaration));
    if (clang_getCursorKind(source) == CXCursor_UnaryOperator &&
        clang_getCursorUnaryOperatorKind(source) == CXUnaryOperator_AddrOf) {
        const auto operands = children_of(source);
        if (operands.size() != 1)
            return std::nullopt;
        source = strip_parens(operands.front());
    }
    if (clang_getCursorKind(source) != CXCursor_DeclRefExpr)
        return std::nullopt;
    const CXCursor target = clang_getCursorReferenced(source);
    if (clang_getCursorKind(target) != CXCursor_FunctionDecl || clang_getCursorLinkage(target) != CXLinkage_Internal ||
        !clang_equalTypes(function, clang_getCanonicalType(clang_getCursorType(target))))
        return std::nullopt;
    const auto integer = [](CXType type) {
        return type.kind >= CXType_Bool && type.kind <= CXType_Int128;
    };
    const int count = clang_getNumArgTypes(function);
    if (count < 0 || !integer(clang_getResultType(function)))
        return std::nullopt;
    for (int i = 0; i < count; ++i) {
        if (!integer(clang_getArgType(function, static_cast<unsigned>(i))))
            return std::nullopt;
    }
    return target;
}

CXCursor resolved_callee(CXCursor call) {
    const CXCursor named = clang_getCursorReferenced(call);
    if (clang_getCursorKind(named) != CXCursor_VarDecl)
        return named;
    const auto children = children_of(call);
    if (children.empty())
        return named;
    const CXCursor operand = strip_parens(children.front());
    if (clang_getCursorKind(operand) != CXCursor_DeclRefExpr ||
        !clang_equalCursors(clang_getCursorReferenced(operand), named))
        return named;
    return fixed_function_target(named).value_or(named);
}

// Whether `function` is declared in namespace `std`, directly or in one of the
// inline namespaces a library puts its declarations in.
bool declared_in_std(CXCursor function) {
    std::string outermost;
    CXCursor parent = bridge::enclosing_scope(function);
    for (unsigned depth = 0; depth < kMaxExpressionDepth && clang_getCursorKind(parent) == CXCursor_Namespace;
         ++depth) {
        outermost = take(clang_getCursorSpelling(parent));
        parent = bridge::enclosing_scope(parent);
    }
    return outermost == "std" && clang_getCursorKind(parent) == CXCursor_TranslationUnit;
}

// Whether `record` is a class the library declares rather than the program:
// one it gives in namespace `std`, or one a system header declares.
bool library_record(CXCursor record) {
    return library_entity(record) || clang_Location_isInSystemHeader(clang_getCursorLocation(record)) != 0;
}

namespace {

// Whether the cast `expression` converts to an rvalue reference type:
// `static_cast<T&&>(o)`. Clang reports such a cast's type without the
// reference, as the type of the xvalue it forms, so the written target is read
// from the cast's own tokens: the `&&` closing its template argument.
bool casts_to_rvalue_reference(CXCursor expression) {
    CXTranslationUnit unit = clang_Cursor_getTranslationUnit(expression);
    CXToken* tokens = nullptr;
    unsigned count = 0;
    clang_tokenize(unit, clang_getCursorExtent(expression), &tokens, &count);
    bool rvalue = false;
    for (unsigned index = 1; index < count; ++index) {
        if (take(clang_getTokenSpelling(unit, tokens[index])) == ">") {
            rvalue = take(clang_getTokenSpelling(unit, tokens[index - 1])) == "&&";
            break;
        }
    }
    clang_disposeTokens(unit, tokens, count);
    return rvalue;
}

// Whether evaluating `expression` does nothing a call's value has to account
// for when its result is discarded: it names an object and reads, writes and
// owes nothing. A variable that is not thread-local or a parameter, a member of
// one named with `.`, and the implicit object (`*this`, `this->`) qualify, as
// does a temporary of an empty class made without a constructor, destructor or
// member of its own to run, `T{}` or `T()`. Anything else may write storage,
// owe an obligation or read through a pointer, and is not inert.
bool inert_object(CXCursor expression, unsigned depth = 0) {
    if (depth > kMaxExpressionDepth) {
        return false;
    }
    expression = strip_parens(expression);
    const std::vector<CXCursor> children = children_of(expression);
    switch (clang_getCursorKind(expression)) {
        case CXCursor_DeclRefExpr: {
            // Naming a thread-local variable may run its initialization.
            const CXCursor declaration = clang_getCursorReferenced(expression);
            return clang_getCursorKind(declaration) == CXCursor_ParmDecl ||
                   (clang_getCursorKind(declaration) == CXCursor_VarDecl &&
                    clang_getCursorTLSKind(declaration) == CXTLS_None);
        }
        case CXCursor_MemberRefExpr: {
            const std::optional<CXCursor> named = accessed_object(expression);
            if (!named.has_value()) {
                return false;
            }
            if (clang_Cursor_isNull(*named) != 0) {
                return true; // a member of the implicit object, named alone
            }
            const CXCursor object = strip_parens(*named);
            if (clang_getCanonicalType(clang_getCursorType(object)).kind == CXType_Pointer) {
                return clang_getCursorKind(object) == CXCursor_CXXThisExpr;
            }
            return inert_object(object, depth + 1);
        }
        case CXCursor_UnaryOperator:
            return clang_getCursorUnaryOperatorKind(expression) == CXUnaryOperator_Deref && children.size() == 1 &&
                   clang_getCursorKind(strip_parens(children.front())) == CXCursor_CXXThisExpr;
        case CXCursor_CXXFunctionalCastExpr:
        case CXCursor_CallExpr:
        case CXCursor_InitListExpr:
            break;
        default:
            return false;
    }
    // A temporary `T{}` or `T()`: its value-initialization runs nothing only
    // where the class declares no member, base, constructor or destructor.
    const bool empty_initializer =
        clang_getCursorKind(expression) == CXCursor_CallExpr
            ? clang_getCursorKind(clang_getCursorReferenced(expression)) == CXCursor_Constructor &&
                  clang_Cursor_getNumArguments(expression) == 0
            : std::ranges::all_of(children, [](CXCursor child) {
                  return clang_isExpression(clang_getCursorKind(child)) == 0 ||
                         (clang_getCursorKind(child) == CXCursor_InitListExpr && children_of(child).empty());
              });
    if (!empty_initializer) {
        return false;
    }
    // A specialization of a class template is not read: what its members
    // are is what the instantiation made of them.
    const CXType type = clang_getCanonicalType(clang_getCursorType(expression));
    const CXCursor record = clang_getCursorDefinition(clang_getTypeDeclaration(type));
    if (type.kind != CXType_Record || clang_Cursor_isNull(record) != 0 || record_has_base(type) ||
        !record_fields(type).empty() || clang_Cursor_isNull(clang_getSpecializedCursorTemplate(record)) == 0) {
        return false;
    }
    return std::ranges::none_of(children_of(record), [](CXCursor member) {
        const CXCursorKind kind = clang_getCursorKind(member);
        return kind == CXCursor_FieldDecl || kind == CXCursor_Constructor || kind == CXCursor_Destructor ||
               (kind == CXCursor_CXXMethod && clang_CXXMethod_isVirtual(member) != 0);
    });
}

// Whether the call `call` of `callee` names it by an expression referring to
// it, `Twice::operator()(x)` or `o.operator()(x)`, rather than through its
// operator, where the call's first child is the object it is written on.
bool names_callee(CXCursor call, CXCursor callee) {
    const std::vector<CXCursor> children = children_of(call);
    return !children.empty() &&
           clang_equalCursors(clang_getCursorReferenced(strip_parens(children.front())), callee) != 0;
}

} // namespace

bool closure_record(CXCursor record) {
    return take(clang_getTypeSpelling(clang_getCursorType(record))).starts_with("(lambda");
}

// Whether `call` runs static operator `callee`, an `operator()` or an
// `operator[]` (C++23), through its operator on an object, `Twice{}(x)` or
// `t[i]`. Clang passes that object first, as for any operator, though the
// function has no implicit object and no parameter receives it; a call naming
// the function, `Twice::operator()(x)`, passes none. A variadic one is not read
// this way: its arguments are not counted against its parameters.
bool static_operator_form(CXCursor call, CXCursor callee) {
    if (clang_getCursorKind(callee) != CXCursor_CXXMethod || clang_CXXMethod_isStatic(callee) == 0 ||
        clang_Cursor_isVariadic(callee) != 0 ||
        clang_Cursor_getNumArguments(call) != clang_Cursor_getNumArguments(callee) + 1) {
        return false;
    }
    const std::string name = take(clang_getCursorSpelling(callee));
    return (name == "operator()" || name == "operator[]") && !names_callee(call, callee);
}

namespace {

// Why the call `call` of static member function `callee` is not modeled, or
// nothing when it is (SPEC.md CLASS-012, CLASS-015). Such a function has no
// object, but C++ evaluates the object a call names it through and discards
// it: `o.f()` evaluates `o`, and `Twice{}(x)` evaluates `Twice{}`
// ([expr.ref], [over.call.object]). The call's value states only the
// function's, so that object must be one whose evaluation does nothing. A
// static operator called through its operator passes the object first, and
// its parameters receive the arguments after it (`call_argument`); a variadic
// one is refused there, since its object cannot be told apart that way.
std::optional<std::string> static_call_refusal(CXCursor call, CXCursor callee) {
    const std::string name = "'" + qualified_name_of(callee) + "'";
    std::optional<CXCursor> object;
    if (static_operator_form(call, callee)) {
        object = clang_Cursor_getArgument(call, 0);
    } else if (clang_Cursor_isVariadic(callee) != 0 && !names_callee(call, callee) &&
               take(clang_getCursorSpelling(callee)).starts_with("operator")) {
        return name + " is a variadic static operator, and a call of one through its operator is not modeled: its "
                      "arguments are not counted against its parameters, so the object it is written on is not told "
                      "apart from them (SPEC.md CONSTRUCT-056, CONSTRUCT-061)";
    } else if (const std::vector<CXCursor> children = children_of(call); !children.empty()) {
        const CXCursor named = strip_parens(children.front());
        if (clang_getCursorKind(named) == CXCursor_MemberRefExpr) {
            object = named;
        }
    }
    if (object.has_value() && !inert_object(*object)) {
        return name +
               " is a static member function, and C++ evaluates the object this call names it through and "
               "discards it; that object is not a parameter, a variable that is not thread-local, a member of one "
               "named with '.', the implicit object or a temporary of an empty class, whose evaluation does "
               "nothing, so what evaluating it does is not modeled; name the function by its class instead, as "
               "in " +
               qualified_name_of(callee) + "(...) (SPEC.md CLASS-012, CLASS-015)";
    }
    return std::nullopt;
}

} // namespace

// Whether a call runs the function a pointer to member designates:
// `(object.*f)()` or `(pointer->*f)()`. Which function that is, is a value.
bool calls_through_member_pointer(CXCursor call) {
    const std::vector<CXCursor> children = children_of(call);
    if (children.empty()) {
        return false;
    }
    const CXCursor callee = strip_parens(children.front());
    if (clang_getCursorKind(callee) != CXCursor_BinaryOperator) {
        return false;
    }
    const enum CXBinaryOperatorKind op = clang_getCursorBinaryOperatorKind(callee);
    return op == CXBinaryOperator_PtrMemD || op == CXBinaryOperator_PtrMemI;
}

// libclang lists the explicit template arguments of `o.f<a>()` as children of
// the access, after the object, and those of `f<a>()` alone. The object is
// written before the member's name and every argument after it, so where the
// member may be a specialization of a function template only what stands before
// the name is the object (SPEC.md CLASS-011).
std::optional<CXCursor> accessed_object(CXCursor access) {
    const CXSourceLocation name = clang_getCursorLocation(access);
    const auto placed = [](CXSourceLocation location) {
        return clang_equalLocations(location, clang_getNullLocation()) == 0;
    };
    // An access the program does not write, as a conversion's, has no place and
    // no template arguments written either.
    const bool specialized =
        placed(name) && clang_Cursor_isNull(clang_getSpecializedCursorTemplate(clang_getCursorReferenced(access))) == 0;
    CXCursor object = clang_getNullCursor();
    for (const CXCursor child : children_of(access)) {
        // A qualifier, `Base::` in `b.Base::f()`, names the member, which Clang
        // has resolved; it is no part of the object.
        if (clang_isExpression(clang_getCursorKind(child)) == 0) {
            continue;
        }
        if (specialized) {
            const CXSourceLocation written = clang_getRangeStart(clang_getCursorExtent(child));
            if (!placed(written)) {
                return std::nullopt;
            }
            if (clang_isBeforeInTranslationUnit(name, written) != 0) {
                continue;
            }
            if (clang_isBeforeInTranslationUnit(written, name) == 0) {
                return std::nullopt;
            }
        }
        if (clang_Cursor_isNull(object) == 0) {
            return std::nullopt;
        }
        object = child;
    }
    return object;
}

bool names_no_object(CXCursor access) {
    const std::optional<CXCursor> object = accessed_object(access);
    return !object.has_value() || clang_Cursor_isNull(*object) != 0;
}

// Whether `call` runs member function `callee` written as an operator, `o[i]`
// or `o(x)`, rather than named on its object, `o.f()`. A call that names its
// function does so by a member access to it; an operator names none, and
// Clang passes its object as the call's first argument, before the arguments
// of the operator's own parameters (SPEC.md CONSTRUCT-056, CONSTRUCT-061):
// one argument more than the function has parameters, a default argument
// counted where it is used.
bool operator_form(CXCursor call, CXCursor callee) {
    if (!has_implicit_object(callee) || clang_Cursor_getNumArguments(call) < 1 ||
        clang_Cursor_getNumArguments(call) != clang_Cursor_getNumArguments(callee) + 1) {
        return false;
    }
    const std::vector<CXCursor> children = children_of(call);
    return !children.empty() && (clang_getCursorKind(children.front()) != CXCursor_MemberRefExpr ||
                                 clang_equalCursors(clang_getCursorReferenced(children.front()), callee) == 0);
}

// The argument `call` passes for parameter `parameter` of `callee`: the
// operator form passes its object first, so its arguments stand one later, as
// a static operator's do.
CXCursor call_argument(CXCursor call, CXCursor callee, unsigned parameter) {
    const bool object_first = operator_form(call, callee) || static_operator_form(call, callee);
    return clang_Cursor_getArgument(call, parameter + (object_first ? 1U : 0U));
}

// How many arguments `call` passes for the parameters of `callee`, its object
// aside; negative where they could not be resolved.
int call_argument_count(CXCursor call, CXCursor callee) {
    const int count = clang_Cursor_getNumArguments(call);
    return operator_form(call, callee) || static_operator_form(call, callee) ? count - 1 : count;
}

// EXPR-022. For a binary operation on two named objects, neither
// argument needs an evaluation order. Delegate to the selected member
// and its contract, including any reversal already performed by Clang.
static bool binary_record_call(CXCursor call, CXCursor callee, CXCursor record, const std::string& name) {
    if (clang_CXXMethod_isConst(callee) == 0 || clang_Cursor_getNumArguments(callee) != 1 ||
        clang_Cursor_getNumArguments(call) != 2 || clang_Cursor_isVariadic(callee) != 0)
        return false;
    if (name != "operator==" && name != "operator!=" && name != "operator<" && name != "operator>" &&
        name != "operator<=" && name != "operator>=" && name != "operator+" && name != "operator-" &&
        name != "operator*" && name != "operator/" && name != "operator%")
        return false;
    const auto same_class = [&](CXType type) {
        const auto canonical = clang_getCanonicalType(type);
        return canonical.kind == CXType_Record && clang_isVolatileQualifiedType(canonical) == 0 &&
               clang_equalCursors(clang_getCanonicalCursor(clang_getTypeDeclaration(canonical)),
                                  clang_getCanonicalCursor(record)) != 0;
    };
    const auto parameter = clang_getCanonicalType(clang_getCursorType(clang_Cursor_getArgument(callee, 0)));
    if (parameter.kind != CXType_LValueReference || clang_isConstQualifiedType(clang_getPointeeType(parameter)) == 0 ||
        !same_class(clang_getPointeeType(parameter)))
        return false;
    for (unsigned index = 0; index < 2; ++index) {
        const auto actual = strip_parens(clang_Cursor_getArgument(call, index));
        if (clang_getCursorKind(actual) != CXCursor_DeclRefExpr || !same_class(clang_getCursorType(actual)))
            return false;
    }
    return true;
}

// EXPR-022, CONSTRUCT-058. A prefix call passes its named object.
// In postfix syntax Clang supplies an additional int argument of zero
// ([over.inc]). Check that argument and keep it for the ordinary call
// precondition. An explicit member call keeps its written argument.
static bool step_operator(CXCursor call, CXCursor callee, const std::string& name) {
    if ((name != "operator++" && name != "operator--") || !operator_form(call, callee) ||
        clang_Cursor_isVariadic(callee))
        return false;
    const auto object = strip_parens(clang_Cursor_getArgument(call, 0));
    if (clang_getCursorKind(object) != CXCursor_DeclRefExpr)
        return false;
    if (clang_Cursor_getNumArguments(callee) == 0)
        return true;
    if (clang_Cursor_getNumArguments(callee) != 1)
        return false;
    const auto argument = call_argument(call, callee, 0);
    return clang_getCursorKind(argument) == CXCursor_IntegerLiteral &&
           clang_getCanonicalType(clang_getCursorType(argument)).kind == CXType_Int && constant_index_of(argument) == 0;
}

// Why the operator `call` runs is not modeled, where it is not.
// Supported operators of the program's own classes are member
// function calls written another way, and are modeled as those are (SPEC.md
// CONSTRUCT-056, CONSTRUCT-061).
std::optional<std::string> unmodeled_operator(CXCursor call, CXCursor callee) {
    // A static member function, a static operator of C++23 included, has no
    // implicit object, yet the object a call names it through or writes its
    // operator on is evaluated all the same. Called through its operator, a
    // static one is an operator as much as any other is.
    if (clang_getCursorKind(callee) == CXCursor_CXXMethod && clang_CXXMethod_isStatic(callee) != 0) {
        if (std::optional<std::string> refusal = static_call_refusal(call, callee)) {
            return refusal;
        }
        if (!static_operator_form(call, callee)) {
            return std::nullopt;
        }
    } else if (!operator_form(call, callee)) {
        return std::nullopt;
    }
    const CXCursor record = enclosing_record(callee);
    const std::string name = "'" + qualified_name_of(callee) + "'";
    // A call this implementation follows lowers the lambda's body before the
    // call is read (closure_lowering.cpp); reaching here, it does not.
    if (closure_record(record)) {
        return "a lambda's call operator is not modeled here: a call of a lambda is followed only in a verified "
               "body's statements, of a closure local the body creates from a lambda expression or of a lambda "
               "called where it is written (SPEC.md CONSTRUCT-078)";
    }
    if (library_record(record)) {
        return name + " is an operator of library type '" + take(clang_getTypeSpelling(clang_getCursorType(record))) +
               "', which this implementation does not model (SPEC.md STDMODEL-001)";
    }
    const std::string spelled = take(clang_getCursorSpelling(callee));
    if (binary_record_call(call, callee, record, spelled))
        return std::nullopt;
    if (step_operator(call, callee, spelled))
        return std::nullopt;
    if (spelled != "operator[]" && spelled != "operator()") {
        return name + " is outside the modeled subscript, call and binary member operators of the program's own "
                      "classes. Binary arithmetic and comparisons require two named objects of the same class and "
                      "a const member taking a const reference (SPEC.md EXPR-022, CONSTRUCT-056, CONSTRUCT-061)";
    }
    return std::nullopt;
}

// Whether `expression` forms a new value rather than naming storage, so that a
// reference parameter bound to it binds a temporary no one names after the
// call. Only a form that never designates existing storage counts; any other is
// taken to name storage, so nothing that does is mistaken for a temporary.
bool is_prvalue(CXCursor expression) {
    // No reference binds a bit-field: a `const` one binds a temporary holding
    // its value, which Clang writes as an implicit node over the access, and
    // that temporary is what the reference designates ([dcl.init.ref]).
    for (CXCursor outer = expression;;) {
        const std::vector<CXCursor> inner = children_of(outer);
        if (clang_getCursorKind(outer) == CXCursor_UnexposedExpr) {
            if (accessed_bit_field(outer).has_value()) {
                return true;
            }
            break;
        }
        if (clang_getCursorKind(outer) != CXCursor_ParenExpr || inner.size() != 1) {
            break;
        }
        outer = inner[0];
    }
    expression = strip_parens(expression);
    switch (clang_getCursorKind(expression)) {
        case CXCursor_IntegerLiteral:
        case CXCursor_CharacterLiteral:
        case CXCursor_FloatingLiteral:
        case CXCursor_CXXBoolLiteralExpr:
        case CXCursor_CXXNullPtrLiteralExpr:
            return true;
        case CXCursor_BinaryOperator:
            switch (clang_getCursorBinaryOperatorKind(expression)) {
                case CXBinaryOperator_Assign:
                case CXBinaryOperator_MulAssign:
                case CXBinaryOperator_DivAssign:
                case CXBinaryOperator_RemAssign:
                case CXBinaryOperator_AddAssign:
                case CXBinaryOperator_SubAssign:
                case CXBinaryOperator_ShlAssign:
                case CXBinaryOperator_ShrAssign:
                case CXBinaryOperator_AndAssign:
                case CXBinaryOperator_XorAssign:
                case CXBinaryOperator_OrAssign:
                case CXBinaryOperator_Comma:
                case CXBinaryOperator_PtrMemD:
                case CXBinaryOperator_PtrMemI:
                case CXBinaryOperator_Invalid:
                    return false;
                default:
                    return true;
            }
        case CXCursor_UnaryOperator:
            switch (clang_getCursorUnaryOperatorKind(expression)) {
                case CXUnaryOperator_Deref:
                case CXUnaryOperator_PreInc:
                case CXUnaryOperator_PreDec:
                case CXUnaryOperator_Real:
                case CXUnaryOperator_Imag:
                case CXUnaryOperator_Extension:
                case CXUnaryOperator_Coawait:
                case CXUnaryOperator_Invalid:
                    return false;
                default:
                    return true;
            }
        case CXCursor_CallExpr: {
            const CXCursor function = clang_getCursorReferenced(expression);
            if (clang_Cursor_isNull(function) != 0) {
                return false;
            }
            const CXTypeKind returned = clang_getCanonicalType(clang_getCursorResultType(function)).kind;
            return returned != CXType_LValueReference && returned != CXType_RValueReference &&
                   returned != CXType_Invalid;
        }
        default:
            return false;
    }
}

// The object an expression that names an object as an rvalue designates:
// `std::move(o)`, `std::forward<T>(o)` and `static_cast<T&&>(o)` each designate
// `o` itself, so a member function called on one is called on `o`'s storage.
// A ref-qualifier decides which of these a call may be made on, and Clang has
// checked it (SPEC.md CLASS-009, CLASS-011). Any other expression is returned
// as it is: a temporary is a new object, not the one it was made from.
CXCursor designated_object(CXCursor expression) {
    expression = strip_parens(expression);
    const CXCursorKind kind = clang_getCursorKind(expression);
    if (kind == CXCursor_CallExpr && clang_Cursor_getNumArguments(expression) == 1) {
        const CXCursor function = clang_getCursorReferenced(expression);
        const std::string name = take(clang_getCursorSpelling(function));
        if ((name == "move" || name == "forward") && library_entity(function)) {
            return strip_parens(clang_Cursor_getArgument(expression, 0));
        }
    }
    if (kind == CXCursor_CXXStaticCastExpr && casts_to_rvalue_reference(expression)) {
        if (const std::optional<CXCursor> operand = bridge::cast_operand(expression)) {
            return strip_parens(*operand);
        }
    }
    return expression;
}

// The object `call`, a call of non-static member function `callee`, is made on.
// Only an object this implementation can name as storage qualifies: the
// caller's implicit object, a local or a parameter, a member or an element of
// one at a constant, or a temporary a constructor of the program makes. An
// object reached through a pointer, any other temporary, or the base subobject
// of another object is refused, since the callee's implicit object would then
// be storage the caller does not track.
std::expected<CallObject, std::string> call_object(CXCursor call, CXCursor callee) {
    const std::vector<CXCursor> children = children_of(call);
    const CXCursor callee_record = enclosing_record(callee);
    const std::string base_class =
        "this call converts its object to a base class, whose place in the object is not modeled";
    const auto embed = [&](CallObject object, CXCursor record) -> std::expected<CallObject, std::string> {
        if (clang_Cursor_isNull(record))
            return std::unexpected(base_class + " (SPEC.md CLASS-015)");
        if (clang_equalCursors(record, callee_record))
            return object;
        // The pointer's capability describes the declared pointee. Do not
        // re-interpret a capability at another type using a layout map.
        if (object.through_pointer)
            return std::unexpected(base_class + ": the object is reached through a pointer, whose capability is stated "
                                                "for its own type only (SPEC.md CLASS-015)");
        // A base with no data member has no place for a receiver leaf to stand
        // at, so it needs no embedding: `receiver_of` refuses one a base of
        // whose own holds storage (CLASS-008).
        if (record_fields(clang_getCursorType(callee_record)).empty()) {
            object.base_fields.emplace();
            return object;
        }
        auto positions = bridge::base_positions(clang_getCursorType(callee_record), clang_getCursorType(record));
        if (!positions) {
            const auto bases = bridge::base_decomposition(clang_getCursorType(record));
            return std::unexpected(base_class + (bases ? std::string() : ": " + bases.error()) +
                                   " (SPEC.md CLASS-015)");
        }
        object.base_fields = std::move(*positions);
        return object;
    };
    if (std::optional<std::string> refused = unmodeled_operator(call, callee)) {
        return std::unexpected(std::move(*refused));
    }
    std::vector<CXCursor> member;
    if (operator_form(call, callee)) {
        // An operator's object is its first operand, `o` in `o[i]` and `o(x)`.
        member.push_back(clang_Cursor_getArgument(call, 0));
    } else if (children.empty() || clang_getCursorKind(children.front()) != CXCursor_MemberRefExpr) {
        return std::unexpected("call does not resolve to an ordinary function or to a member function named on its "
                               "object");
    } else {
        const std::optional<CXCursor> object = accessed_object(children.front());
        if (!object.has_value()) {
            return std::unexpected("the object of this call was not resolved");
        }
        if (clang_Cursor_isNull(*object) == 0) {
            member.push_back(*object);
        }
    }
    if (member.empty()) {
        // An inherited unqualified call is rooted in the calling class,
        // not in the class of the member declaration Clang selected.
        const auto record = implicit_object_class(call, callee);
        if (!record)
            return std::unexpected("the implicit object of this call was not resolved");
        return embed(CallObject{*record, {}, true}, *record);
    }
    if (const auto record = original_this_record(member.front())) {
        return embed(CallObject{*record, {}, true}, *record);
    }
    const CXCursor designated = designated_object(member.front());
    const CXCursor written = original_base_object(designated);
    // `T(a).f()` runs on the temporary `T(a)` makes, whose places the step that
    // made it tracks under the construction (constructed_objects.cpp).
    if (const std::optional<CXCursor> made = provided_construction(written)) {
        const CXType made_type = clang_getCanonicalType(clang_getCursorType(written));
        return embed(CallObject{*made, {}, false}, clang_getCanonicalCursor(clang_getTypeDeclaration(made_type)));
    }
    const auto access = resolve_access(written);
    if (!access.has_value()) {
        return std::unexpected("the object of this call is not storage this implementation can name, such as a "
                               "local, a parameter, a member of one, or what a pointer parameter designates");
    }
    // `p->f()` names the object `p` designates without writing a `*`: the
    // member access dereferences a pointer-typed operand.
    CXType object_type = clang_getCanonicalType(clang_getCursorType(written));
    const bool arrow = object_type.kind == CXType_Pointer;
    if (arrow) {
        object_type = clang_getCanonicalType(clang_getPointeeType(object_type));
    }
    const bool through_pointer = arrow || access->dereferenced;
    // The pointer must be one the contract names, a parameter, since a
    // capability is stated about a parameter; the object it designates is then
    // a place, reached under that capability (SPEC.md CLASS-011, VERIFIED-038).
    if (through_pointer && (clang_getCursorKind(access->declaration) != CXCursor_ParmDecl ||
                            (arrow && (!access->path.empty() || access->dereferenced)))) {
        return std::unexpected("a member function called through a pointer is modeled only where the pointer is a "
                               "parameter a capability is stated for");
    }
    const CXCursor object_record = clang_getCanonicalCursor(clang_getTypeDeclaration(object_type));
    return embed(
        CallObject{access->declaration, access->path, access->receiver, through_pointer, std::nullopt, *access},
        object_record);
}

std::optional<std::vector<PlaceStep>> receiver_path(const CallObject& object, const std::vector<PlaceStep>& leaf) {
    if (object.path.size() > kMaxPlaceDepth || leaf.size() > kMaxPlaceDepth - object.path.size())
        return std::nullopt;
    auto path = object.path;
    path.insert(path.end(), leaf.begin(), leaf.end());
    if (object.base_fields) {
        if (leaf.empty() || leaf.front().kind != PlaceStep::Kind::Field ||
            leaf.front().index >= object.base_fields->size())
            return std::nullopt;
        const auto field = (*object.base_fields)[leaf.front().index];
        if (field >= kMaxTrackedLeaves)
            return std::nullopt;
        path[object.path.size()].index = static_cast<std::uint32_t>(field);
    }
    return path;
}

// The place of the object a member call is made on, at `path` within the
// caller's storage: tracked storage of the caller, or the dereference place the
// statement formed for an object a pointer designates (SPEC.md CLASS-011).
std::optional<std::size_t> object_place(const Locals& locals, const Signature& signature, const CallObject& object,
                                        const std::vector<PlaceStep>& path) {
    const std::vector<Expr> terms = index_terms(object.access, signature, locals);
    return object.through_pointer ? pointee_place(locals, signature.parameters, object.declaration, path, terms)
                                  : find_local(locals, object.declaration, path, &terms);
}

// What a member call passes for one leaf of the callee's implicit object: the
// caller's own storage at `path`, read at its current version, or in a clause
// the caller's leaf standing there, or the member of a parameter passed by
// value at `path` (SPEC.md CLASS-011).
Expr receiver_argument(const CallObject& object, const std::vector<PlaceStep>& path, const ReceiverLeaf& leaf,
                       const Signature& signature, const Locals& locals, CXCursor at) {
    std::optional<Expr> whole_value;
    std::size_t from = 0;
    // A clause reads a parameter passed by value as the one value it holds,
    // which a call made on it is handed member by member; no clause writes it.
    const auto by_value = [&]() -> std::optional<Expr> {
        const std::optional<std::uint32_t> position = signature.position_of(object.declaration);
        if (!position.has_value() || object.receiver || object.through_pointer ||
            passing_of(clang_getCursorType(object.declaration)) != source::ParameterPassing::Value) {
            return std::nullopt;
        }
        Expr parameter;
        parameter.type = convert_type(clang_getCursorType(object.declaration));
        parameter.location = presumed_location(clang_getCursorLocation(at));
        parameter.node = ParameterRef{*position, bridge::parameter_spelling(object.declaration)};
        return parameter;
    };
    if (signature.clause && !object.receiver) {
        whole_value = by_value();
        if (!whole_value.has_value()) {
            return unsupported_expression(
                at, "a clause calls a member function only on the implicit object or on a parameter passed by value");
        }
    } else if (signature.clause) {
        if (!signature.receiver.has_value() ||
            clang_equalCursors(object.declaration, signature.receiver->record) == 0) {
            return unsupported_expression(
                at, "a clause calls a member function only on the implicit object or on a parameter passed by value");
        }
        const std::optional<std::size_t> index = signature.receiver->leaf_at(path);
        if (!index.has_value()) {
            return unsupported_expression(at, "the implicit object has no tracked member where the callee's '" +
                                                  leaf.spelling + "' stands");
        }
        Expr expr;
        expr.type = signature.receiver->leaves[*index].type;
        expr.type.refinements.clear(); // a read names the value, not the storage's type
        expr.location = presumed_location(clang_getCursorLocation(at));
        expr.node = ParameterRef{static_cast<std::uint32_t>(*index), signature.receiver->leaves[*index].spelling};
        return expr;
    } else if (const std::optional<std::size_t> entry = object_place(locals, signature, object, path)) {
        return read_place(locals, *entry, at);
    } else if (object.through_pointer) {
        return unsupported_expression(at, "the place the callee's '" + leaf.spelling +
                                              "' stands at in the object this call is made on was not formed");
    } else if (const std::optional<std::size_t> whole = find_local(locals, object.declaration);
               whole.has_value() && locals[*whole].read_only) {
        // An object this body reads as one whole value is projected to the
        // leaf: one a parameter designates by reference, at the value its
        // place holds where the call is made, and a parameter passed by value
        // that is not tracked member by member, at the value it arrived with
        // -- nothing writes that one, since a write to it is refused and an
        // unsafe block that may change it refuses the body (SPEC.md
        // UNSAFE-005).
        whole_value = read_place(locals, *whole, at);
        from = locals[*whole].path.size();
    } else if (std::ranges::none_of(locals, [&](const Local& local) {
                   return clang_equalCursors(local.declaration, object.declaration) != 0;
               })) {
        whole_value = by_value();
    }
    if (whole_value.has_value() && path.size() >= from) {
        Expr value = std::move(*whole_value);
        for (std::size_t step = from; step < path.size(); ++step) {
            const PlaceStep& taken = path[step];
            if (taken.kind == PlaceStep::Kind::SymbolicElement || !value.type.representation.rejection.empty() ||
                taken.index >= value.type.projections.size()) {
                return unsupported_expression(at, "the object of this call has a member this body cannot state where "
                                                  "the callee's '" +
                                                      leaf.spelling + "' stands");
            }
            Expr component;
            component.type = value.type.projections[taken.index];
            component.location = value.location;
            component.node = Projection{taken.index, {std::move(value)}};
            value = std::move(component);
        }
        return value;
    }
    return unsupported_expression(at, "the object of this call has storage this body does not track where the "
                                      "callee's '" +
                                          leaf.spelling + "' stands");
}

} // namespace cppl::clangbridge::detail
