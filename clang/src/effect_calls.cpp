#include "access.hpp"
#include "aggregate_values.hpp"
#include "call_objects.hpp"
#include "closures.hpp"
#include "constructors.hpp"
#include "cppl/source/storage.hpp"
#include "default_arguments.hpp"
#include "entry_values.hpp"
#include "implementation_entities.hpp"
#include "nested_effects.hpp"
#include "places.hpp"
#include "refinements.hpp"
#include "signature.hpp"
#include "types.hpp"
#include "unsafe.hpp"

#include <algorithm>
#include <clang-c/Index.h>
#include <cstddef>
#include <optional>
#include <vector>

// The calls inside a full-expression the walk over its side effects follows
// (nested_effects.cpp): what a call of the program's own functions writes of
// what it is handed, and which of its arguments are braced lists initializing
// the parameter they are passed to.
namespace cppl::clangbridge::detail {

namespace {

// A function of the program or of a third party's header: an ordinary function or
// a member function a verified body may call, whose effects its declaration
// states. An implementation's own function has those its model gives it (SPEC.md
// STDMODEL-018), and `old(e)` in a postcondition is written as a call of a
// function no program has and nothing runs (entry_values.cpp).
std::optional<CXCursor> program_callee(CXCursor call) {
    if (clang_getCursorKind(call) != CXCursor_CallExpr) {
        return std::nullopt;
    }
    const CXCursor callee = clang_getCursorReferenced(call);
    const CXCursorKind kind = clang_getCursorKind(callee);
    if (kind != CXCursor_FunctionDecl && kind != CXCursor_CXXMethod && kind != CXCursor_ConversionFunction) {
        return std::nullopt;
    }
    if (implementation_entity(callee) || entry_marker(callee)) {
        return std::nullopt;
    }
    return callee;
}

// The constructor of the program `construction` runs on the object it initializes.
std::optional<CXCursor> program_constructor(CXCursor construction) {
    const CXCursor constructor = clang_getCursorReferenced(construction);
    if (clang_getCursorKind(constructor) != CXCursor_Constructor || !provided_construction(construction).has_value() ||
        implementation_entity(constructor)) {
        return std::nullopt;
    }
    return constructor;
}

} // namespace

Effect effect_of(CXCursor cursor) {
    const CXCursorKind kind = clang_getCursorKind(cursor);
    if (kind == CXCursor_BinaryOperator && clang_getCursorBinaryOperatorKind(cursor) == CXBinaryOperator_Assign) {
        return Effect::Assignment;
    }
    if (kind == CXCursor_CompoundAssignOperator) {
        return Effect::Update;
    }
    if (kind == CXCursor_UnaryOperator) {
        switch (clang_getCursorUnaryOperatorKind(cursor)) {
            case CXUnaryOperator_PreInc:
            case CXUnaryOperator_PreDec:
                return Effect::Update;
            case CXUnaryOperator_PostInc:
            case CXUnaryOperator_PostDec:
                return Effect::Postfix;
            default:
                break;
        }
    }
    return Effect::None;
}

namespace {

// Whether evaluating `cursor` writes nothing its function is handed: it holds
// no write, and every function it calls writes nothing it is handed either.
// `seen` holds the functions being asked about, each of whose writes would be
// found in its own body.
bool evaluation_only_reads(CXCursor cursor, std::vector<CXCursor>& seen, unsigned depth);

// Whether `function`, defined in this unit as one return statement, writes
// nothing it is handed, which its body shows and its parameter types, holding
// a `mutable` member, do not. A virtual function may run an override instead.
bool definition_only_reads(CXCursor function, std::vector<CXCursor>& seen, unsigned depth) {
    const CXCursor definition = clang_getCursorDefinition(function);
    if (clang_Cursor_isNull(definition) != 0 || clang_CXXMethod_isVirtual(function) != 0) {
        return false;
    }
    const CXCursor identity = clang_getCanonicalCursor(function);
    if (std::ranges::any_of(seen, [&](CXCursor known) { return clang_equalCursors(known, identity) != 0; })) {
        return true;
    }
    seen.push_back(identity);
    const std::vector<CXCursor> statements = bridge::children_of(body_of(definition));
    return statements.size() == 1 && clang_getCursorKind(statements.front()) == CXCursor_ReturnStmt &&
           evaluation_only_reads(statements.front(), seen, depth + 1);
}

bool evaluation_only_reads(CXCursor cursor, std::vector<CXCursor>& seen, unsigned depth) {
    const CXCursorKind kind = clang_getCursorKind(cursor);
    if (depth > kMaxExpressionDepth || effect_of(cursor) != Effect::None || kind == CXCursor_LambdaExpr ||
        kind == CXCursor_CXXNewExpr || kind == CXCursor_CXXDeleteExpr || kind == CXCursor_CXXThrowExpr ||
        kind == CXCursor_StmtExpr) {
        return false;
    }
    if (kind == CXCursor_CallExpr) {
        const CXCursor callee = clang_getCursorReferenced(cursor);
        const CXCursorKind called = clang_getCursorKind(callee);
        if ((called != CXCursor_FunctionDecl && called != CXCursor_CXXMethod) ||
            (has_implicit_object(callee) && may_write_object(callee))) {
            return false;
        }
        for (const CXCursor parameter : parameters_of(callee)) {
            const CXType declared = clang_getCursorType(parameter);
            if (may_write_through(declared) &&
                (!reads_by_const_reference(declared) || !definition_only_reads(callee, seen, depth + 1))) {
                return false;
            }
        }
    }
    return std::ranges::all_of(bridge::children_of(cursor),
                               [&](CXCursor child) { return evaluation_only_reads(child, seen, depth + 1); });
}

// Keep the receiver's value only for a return with no further calls or
// hidden initializers. An omitted member might evaluate user code.
bool explicit_operands(CXCursor cursor, unsigned depth) {
    const auto kind = clang_getCursorKind(cursor);
    if (depth > kMaxExpressionDepth || kind == CXCursor_CallExpr)
        return false;
    const auto children = bridge::children_of(cursor);
    if (kind == CXCursor_UnexposedExpr && children.size() != 1)
        return false;
    if (kind == CXCursor_InitListExpr) {
        const auto type = clang_getCanonicalType(clang_getCursorType(cursor));
        if (type.kind != CXType_Record || children.size() != bridge::record_fields(type).size())
            return false;
    }
    return std::ranges::all_of(children, [&](CXCursor child) { return explicit_operands(child, depth + 1); });
}

} // namespace

bool reads_receiver_only(CXCursor callee) {
    // ARCH-CALL-001. A body visible by accident must not strengthen an
    // exported declaration. In-class inline definitions are part of
    // the class seen by every caller, including in other units.
    const auto definition = clang_getCursorDefinition(callee);
    if (clang_Cursor_isNull(definition) != 0 || clang_Cursor_isFunctionInlined(definition) == 0 ||
        clang_equalCursors(clang_getCursorLexicalParent(definition), clang_getCursorSemanticParent(definition)) == 0)
        return false;
    std::vector<CXCursor> seen;
    return clang_CXXMethod_isConst(callee) != 0 && definition_only_reads(callee, seen, 0) &&
           explicit_operands(body_of(definition), 0);
}

// How a call of `callee` passes `parameter`: as its type says, save that a
// `const` reference to an object with a `mutable` member is only read by a
// function whose definition writes nothing.
source::ParameterPassing passing_at(CXCursor callee, CXCursor parameter) {
    const CXType declared = clang_getCursorType(parameter);
    const source::ParameterPassing passing = passing_of(declared);
    std::vector<CXCursor> seen;
    if (source::may_write(passing) && reads_by_const_reference(declared) && definition_only_reads(callee, seen, 0)) {
        return source::ParameterPassing::ConstReference;
    }
    return passing;
}

// Whether a call of `callee` may write through the pointer or the view
// `parameter` takes by value: as its type says, save that a function whose
// definition writes nothing only reads it.
bool writes_through_argument(CXCursor callee, CXCursor parameter) {
    const CXType declared = clang_getCursorType(parameter);
    std::vector<CXCursor> seen;
    return !source::aliases_storage(passing_of(declared)) && may_write_through(declared) &&
           !definition_only_reads(callee, seen, 0);
}

// A parameter bound by mutable reference is written where the call returns
// (SPEC.md VERIFIED-030, CLASS-011); one that designates storage by value, a
// pointer to non-const or a span of non-const elements, may be written through
// (VERIFIED-040), and so may every reference, pointer and view a callee whose
// unsafe code writes through `const` access paths is handed (TRUST.md
// TCB-UNSAFE-004).
std::optional<CallWrites> writes_of(CXCursor call, UnsafeEffects* unsafe) {
    const std::optional<CXCursor> callee = program_callee(call);
    if (!callee) {
        return std::nullopt;
    }
    CallWrites writes;
    writes.opaque = writes_unsafely(unsafe, *callee);
    const std::vector<CXCursor> parameters = parameters_of(*callee);
    for (unsigned index = 0; index < parameters.size(); ++index) {
        const CXType declared = clang_getCursorType(parameters[index]);
        if (source::may_write(passing_at(*callee, parameters[index]))) {
            writes.arguments.push_back(call_argument(call, *callee, index));
        } else if (!source::aliases_storage(passing_of(declared)) && may_write_through(declared)) {
            writes.opaque = true;
        }
    }
    // The object is an operator's first operand, and otherwise what the member
    // access naming the function selects from, `this` where it names none.
    if (has_implicit_object(*callee)) {
        const auto receiver = receiver_of(*callee, nullptr);
        if (!receiver || receiver->writes()) {
            const std::vector<CXCursor> children = bridge::children_of(call);
            if (operator_form(call, *callee)) {
                writes.object = clang_Cursor_getArgument(call, 0);
            } else if (!children.empty() && clang_getCursorKind(children.front()) == CXCursor_MemberRefExpr) {
                writes.object = children.front();
            } else {
                writes.object = clang_getNullCursor();
            }
        }
    }
    if (writes.arguments.empty() && !writes.object && !writes.opaque) {
        return std::nullopt;
    }
    return writes;
}

bool constructs_verified(CXCursor call, const std::vector<std::size_t>& verified) {
    const std::optional<CXCursor> constructor =
        clang_getCursorKind(call) == CXCursor_CallExpr ? program_constructor(call) : std::nullopt;
    return constructor.has_value() &&
           std::ranges::contains(verified, physical_offset(clang_getCanonicalCursor(*constructor))) &&
           !destroys_program_object(clang_getCursorType(call));
}

bool returns_object(CXCursor call) {
    const std::optional<CXCursor> callee = program_callee(call);
    const CXType returned = callee ? clang_getCanonicalType(clang_getCursorResultType(*callee)) : CXType{};
    return callee.has_value() && returned.kind == CXType_Record && !closure_call(call).has_value() &&
           aggregates::structural(convert_type(returned));
}

// A braced list passed for a parameter of class type taken by value
// copy-list-initializes the parameter, and one passed for a `const` lvalue
// reference initializes the temporary the reference binds; a mutable lvalue
// reference cannot bind one, and an rvalue reference, which the callee may
// write through, is not modeled (C++ [dcl.init.list], [dcl.init.ref]).
std::vector<BracedArgument> braced_arguments(CXCursor call) {
    std::vector<BracedArgument> lists;
    std::optional<CXCursor> callee = program_callee(call);
    if (!callee) {
        callee = program_constructor(call);
    }
    if (!callee) {
        return lists;
    }
    const std::vector<CXCursor> parameters = parameters_of(*callee);
    for (unsigned index = 0; index < parameters.size(); ++index) {
        const CXCursor argument = call_argument(call, *callee, index);
        if (clang_Cursor_isNull(argument) != 0 || is_default_argument(argument)) {
            continue;
        }
        // An assignment of a derived object copies its base subobject, which the
        // conversion to the base reads from the value the list forms.
        if (const std::optional<CXCursor> derived = bridge::handed_upcast(argument)) {
            const CXCursor object = designated_object(*derived);
            if (aggregates::assigns_whole(call) && clang_Cursor_isNull(aggregates::braced_list(object)) == 0) {
                lists.push_back(BracedArgument{argument, object, false});
            }
            continue;
        }
        // `T{a, b}` initializes the parameter as `{a, b}` does; the node the
        // call reads as its argument is the one the list's value stands for.
        const CXCursor list = bridge::strip_parens(aggregates::copied_value(argument));
        if (clang_Cursor_isNull(aggregates::braced_list(list)) != 0) {
            continue;
        }
        const CXType declared = clang_getCanonicalType(clang_getCursorType(parameters[index]));
        const bool by_value = declared.kind == CXType_Record;
        const bool by_const_reference = declared.kind == CXType_LValueReference &&
                                        clang_isConstQualifiedType(clang_getPointeeType(declared)) != 0 &&
                                        clang_isVolatileQualifiedType(clang_getPointeeType(declared)) == 0;
        if (by_value || by_const_reference) {
            lists.push_back(BracedArgument{argument, list, by_value});
        }
    }
    return lists;
}

} // namespace cppl::clangbridge::detail
