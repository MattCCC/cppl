#include "cppl/clang/resource_program.hpp"
#include "cppl/kernel/term.hpp"
#include "cppl/kernel/types.hpp"
#include "cppl/resource/program.hpp"
#include "cppl/resource/state.hpp"
#include "places.hpp"
#include "resource_lowering.hpp"

#include <algorithm>
#include <clang-c/Index.h>
#include <cstdint>
#include <expected>
#include <optional>
#include <string>
#include <string_view>
#include <utility>
#include <vector>

// Direct calls of the resource program (SPEC.md MEM-058).
//
// A call is admitted only where nothing else in its full-expression can be
// ordered against it with another meaning: as the whole of a local's
// initializer, of an assignment's right operand, of a `return` operand or of
// an expression statement. Its arguments are values that read and never write
// or call, so their order among themselves, which C++ leaves unspecified, is
// immaterial, and each precedes the callee's body ([expr.call],
// [intro.execution]). The callee is named by its USR; the summary it is
// checked against is its own certificate's, which the compile checks in the
// same document (MEM-019).
namespace cppl::clangbridge::detail {

using bridge::children_of;
using bridge::take;

namespace {

constexpr std::string_view kCorrespondence = "MEM-047";
constexpr std::string_view kCalls = "MEM-058";

std::vector<CXCursor> operands_of(CXCursor expression) {
    std::vector<CXCursor> found;
    for (const CXCursor child : children_of(expression)) {
        if (clang_isExpression(clang_getCursorKind(child)) != 0) {
            found.push_back(child);
        }
    }
    return found;
}

CXCursor without_parentheses(CXCursor expression) {
    CXCursor inner = expression;
    while (clang_getCursorKind(inner) == CXCursor_ParenExpr && operands_of(inner).size() == 1) {
        inner = operands_of(inner).front();
    }
    return inner;
}

ResourceRefusal refuse(CXCursor at, std::string message) {
    return resource_refusal(at, std::string(kCalls), std::move(message));
}

// The function a callee expression names: the function's name, alone or as
// the operand of the conversion to a pointer to it Clang inserts. Anything
// else -- a pointer to a function, a reference to one, a member access, a
// dereference -- names no function by itself.
std::optional<CXCursor> named_callee(CXCursor callee) {
    CXCursor named = without_parentheses(callee);
    if (clang_getCursorKind(named) == CXCursor_UnexposedExpr) {
        const std::vector<CXCursor> inner = operands_of(named);
        if (inner.size() != 1) {
            return std::nullopt;
        }
        named = without_parentheses(inner.front());
    }
    if (clang_getCursorKind(named) != CXCursor_DeclRefExpr) {
        return std::nullopt;
    }
    const CXCursor referenced = clang_getCursorReferenced(named);
    // A static member function is a function as any other (MEM-065).
    const CXCursorKind kind = clang_getCursorKind(referenced);
    if (kind != CXCursor_FunctionDecl && (kind != CXCursor_CXXMethod || clang_CXXMethod_isStatic(referenced) == 0)) {
        return std::nullopt;
    }
    return referenced;
}

bool within(CXSourceRange inner, CXSourceRange outer) {
    if (clang_Range_isNull(inner) != 0 || clang_Range_isNull(outer) != 0) {
        return false;
    }
    unsigned inner_begin = 0;
    unsigned inner_end = 0;
    unsigned outer_begin = 0;
    unsigned outer_end = 0;
    CXFile inner_file = nullptr;
    CXFile outer_file = nullptr;
    clang_getFileLocation(clang_getRangeStart(inner), &inner_file, nullptr, nullptr, &inner_begin);
    clang_getFileLocation(clang_getRangeEnd(inner), nullptr, nullptr, nullptr, &inner_end);
    clang_getFileLocation(clang_getRangeStart(outer), &outer_file, nullptr, nullptr, &outer_begin);
    clang_getFileLocation(clang_getRangeEnd(outer), nullptr, nullptr, nullptr, &outer_end);
    return inner_file != nullptr && clang_File_isEqual(inner_file, outer_file) != 0 && outer_begin <= inner_begin &&
           inner_end <= outer_end && inner_begin < inner_end;
}

} // namespace

ResourceRefusal resource_call_inside(CXCursor call) {
    return refuse(call, "a call is modeled by the resource program only as the whole of a local's initializer, "
                        "of an assignment's right operand, of a 'return' operand or of an expression statement; "
                        "one inside another expression, as a condition or as an argument, is not");
}

bool resource_is_call(CXCursor expression) {
    return clang_getCursorKind(without_parentheses(expression)) == CXCursor_CallExpr;
}

// A function with C language linkage may be a function of the C library: its
// name is reserved to the implementation where the C library declares it with
// external linkage ([extern.names]), and Clang gives such a declaration the
// library function's meaning, which its optimizer uses whatever the body
// says (a builtin). libclang reports no builtin, so every function with C
// language linkage is refused, which Clang's USR shows by naming no parameter
// type. A namespace `std`, `posix` or `std` followed by digits is reserved
// ([namespace.std], [namespace.posix], [namespace.future]): a program that
// defines a function there is undefined.
std::optional<std::string> resource_reserved(CXCursor function) {
    if (clang_getCursorKind(function) == CXCursor_FunctionDecl) {
        const std::string usr = take(clang_getCursorUSR(function));
        if (!usr.empty() && usr.find('#') == std::string::npos) {
            return "it has C language linkage, so it may be a function of the C library, whose name is reserved "
                   "and whose meaning the compiler may assume";
        }
    }
    std::optional<std::string> outermost;
    for (CXCursor parent = clang_getCursorSemanticParent(function);
         clang_Cursor_isNull(parent) == 0 && clang_getCursorKind(parent) != CXCursor_TranslationUnit;
         parent = clang_getCursorSemanticParent(parent)) {
        if (clang_getCursorKind(parent) == CXCursor_Namespace) {
            outermost = take(clang_getCursorSpelling(parent));
        }
    }
    if (outermost.has_value() && (*outermost == "posix" || (outermost->starts_with("std") &&
                                                            std::ranges::all_of(outermost->substr(3), [](char c) {
                                                                return c >= '0' && c <= '9';
                                                            })))) {
        return "it is declared in the namespace '" + *outermost + "', which is reserved to the implementation";
    }
    return resource_reserved_name(function); // [extern.names], [lex.name]
}

// A value that may be a call, possibly converted between scalars; any other
// value as MEM-049 lowers it.
ResourceLowering::Lowered<ResourceLowering::Value> ResourceLowering::top_value(CXCursor expression) {
    const CXCursor inner = without_parentheses(expression);
    std::optional<kernel::IntType> to;
    CXCursor call = inner;
    if (clang_getCursorKind(inner) == CXCursor_UnexposedExpr) {
        const std::vector<CXCursor> operands = operands_of(inner);
        if (operands.size() == 1 && resource_is_call(operands.front())) {
            const auto scalar = resource_scalar(clang_getCursorType(inner));
            if (!scalar) {
                return std::unexpected(refuse(inner, "the result of a call converted to " + scalar.error() +
                                                         " is not modeled by the resource program"));
            }
            to = *scalar;
            call = without_parentheses(operands.front());
        }
    }
    if (clang_getCursorKind(call) != CXCursor_CallExpr) {
        return value_of(expression, 0);
    }
    auto result = lower_call(call);
    if (!result) {
        return std::unexpected(result.error());
    }
    if (!result->has_value()) {
        return std::unexpected(
            refuse(call, "the value of a call of a function returning 'void' could not be resolved"));
    }
    if (to.has_value()) { // its definedness owed first (MEM-063)
        return convert_value(std::move(**result), clang_getCursorType(call), clang_getCursorType(inner), inner);
    }
    return std::move(**result);
}

// A direct call: its arguments' values, then one `Call` node whose logical
// result, fresh, is its value (MEM-058).
ResourceLowering::Lowered<std::optional<ResourceLowering::Value>> ResourceLowering::lower_call(CXCursor call) {
    const CXCursor referenced = clang_getCursorReferenced(call);
    const CXCursorKind referenced_kind = clang_getCursorKind(referenced);
    const bool static_member = referenced_kind == CXCursor_CXXMethod && clang_CXXMethod_isStatic(referenced) != 0;
    if (referenced_kind == CXCursor_CXXMethod && !static_member) {
        return lower_member_call(call); // MEM-065
    }
    if (referenced_kind == CXCursor_Constructor || referenced_kind == CXCursor_Destructor ||
        referenced_kind == CXCursor_ConversionFunction) {
        return std::unexpected(refuse(call, "a call of a member function is not modeled by the resource program yet"));
    }
    const std::string name = take(clang_getCursorSpelling(referenced));
    if ((referenced_kind == CXCursor_FunctionDecl || static_member) && name.starts_with("operator")) {
        return std::unexpected(
            refuse(call, "a call of the overloaded operator '" + name + "' is not modeled by the resource program"));
    }
    const std::vector<CXCursor> parts = operands_of(call);
    const std::optional<CXCursor> named = parts.empty() ? std::nullopt : named_callee(parts.front());
    if (!named.has_value() ||
        clang_equalCursors(clang_getCanonicalCursor(*named), clang_getCanonicalCursor(referenced)) == 0) {
        return std::unexpected(refuse(call, "a call through anything but the name of the function it calls (a "
                                            "pointer or reference to a function, a function object, a member) is "
                                            "not modeled by the resource program"));
    }
    if (name.starts_with("__builtin") || name.starts_with("__sync") || name.starts_with("__atomic")) {
        return std::unexpected(
            refuse(call, "a call of the builtin '" + name + "' is not modeled by the resource program"));
    }
    if (!prefix_.empty() && name.starts_with(prefix_)) {
        return std::unexpected(
            refuse(call, "a call of a proof-only function in a body is not modeled by the resource program"));
    }
    const CXCursor definition = clang_getCursorDefinition(referenced);
    if (clang_Cursor_isNull(definition) != 0 || (clang_getCursorKind(definition) != CXCursor_FunctionDecl &&
                                                 clang_getCursorKind(definition) != CXCursor_CXXMethod)) {
        return std::unexpected(refuse(call, "a call of '" + name +
                                                "', which this unit does not define, is not modeled by the resource "
                                                "program"));
    }
    if (clang_Location_isInSystemHeader(clang_getCursorLocation(definition)) != 0) {
        return std::unexpected(refuse(call, "a call of '" + name +
                                                "', which a system header defines, is not modeled by the resource "
                                                "program"));
    }
    if (const std::optional<std::string> reserved = resource_reserved(definition)) {
        return std::unexpected(refuse(call, "a call of '" + name + "', a function reserved to the implementation (" +
                                                *reserved + "), is not modeled by the resource program"));
    }
    if (const std::optional<std::string> unusable = resource_unusable(definition, true)) {
        return std::unexpected(
            refuse(call, "a call of '" + name + "' is not modeled by the resource program: " + *unusable));
    }
    if (clang_Cursor_isVariadic(definition) != 0) {
        return std::unexpected(
            refuse(call, "a call of the variadic function '" + name + "' is not modeled by the resource program"));
    }
    if (clang_Cursor_isNull(clang_getSpecializedCursorTemplate(definition)) == 0) {
        return std::unexpected(refuse(call, "a call of '" + name +
                                                "', a specialization of a function template, is not modeled by the "
                                                "resource program yet"));
    }
    const std::string usr = take(clang_getCursorUSR(definition));
    if (usr.empty()) {
        return std::unexpected(resource_refusal(call, std::string(kCorrespondence),
                                                "the function this call calls could not be identified"));
    }
    if (usr == symbol_) {
        return std::unexpected(refuse(call, "a call of '" + name +
                                                "' from its own body is recursion, which the resource program does "
                                                "not model"));
    }

    const int count = clang_Cursor_getNumArguments(call);
    if (count < 0 || count != clang_Cursor_getNumArguments(definition)) {
        return std::unexpected(
            resource_refusal(call, std::string(kCorrespondence), "the arguments of this call could not be resolved"));
    }
    const CXSourceRange extent = clang_getCursorExtent(call);
    // A callee with pointer parameters is called only where its summary is
    // given, and is passed pointers its summary instantiates (MEM-059).
    const resource::Summary* summary = summary_of(usr);
    std::vector<Passed> passed;
    std::vector<Bound> bound;
    for (int index = 0; index < count; ++index) {
        const CXCursor argument = clang_Cursor_getArgument(call, static_cast<unsigned>(index));
        const CXCursor parameter = clang_Cursor_getArgument(definition, static_cast<unsigned>(index));
        if (!within(clang_getCursorExtent(argument), extent)) {
            return std::unexpected(refuse(call, "a call of '" + name +
                                                    "' that uses a default argument is not modeled by the resource "
                                                    "program"));
        }
        // A reference parameter binds the object its argument designates
        // (MEM-069).
        if (resource_reference_parameter(parameter)) {
            if (summary == nullptr) {
                return std::unexpected(resource_refusal(call, "MEM-069",
                                                        "a call of '" + name +
                                                            "' binding a reference, whose summary the lowering is "
                                                            "not given, is not modeled by the resource program"));
            }
            auto reference = reference_argument(argument, parameter);
            if (!reference) {
                return std::unexpected(std::move(reference.error()));
            }
            passed.push_back(reference->passed);
            bound.push_back(*reference);
            continue;
        }
        if (summaries_ != nullptr && clang_getCanonicalType(clang_getCursorType(parameter)).kind == CXType_Pointer) {
            if (summary == nullptr) {
                return std::unexpected(resource_refusal(call, "MEM-059",
                                                        "a call of '" + name +
                                                            "' passing a pointer, whose resource contract the "
                                                            "lowering is not given, is not modeled by the resource "
                                                            "program"));
            }
            auto pointer = pointer_argument(argument, parameter);
            if (!pointer) {
                return std::unexpected(std::move(pointer.error()));
            }
            passed.push_back(*pointer);
            continue;
        }
        const auto scalar = resource_scalar(clang_getCursorType(parameter));
        if (!scalar) {
            return std::unexpected(refuse(call, "a call of '" + name + "', whose parameter '" +
                                                    take(clang_getCursorSpelling(parameter)) + "' is " +
                                                    scalar.error() + ", is not modeled by the resource program yet"));
        }
        auto value = value_of(argument, 0);
        if (!value) {
            return std::unexpected(value.error());
        }
        if (!(value->type == *scalar)) {
            return std::unexpected(resource_refusal(argument, std::string(kCorrespondence),
                                                    "an argument of this call is not of its parameter's type"));
        }
    }

    std::optional<kernel::IntType> result;
    const CXType returned = clang_getCursorResultType(definition);
    if (clang_getCanonicalType(returned).kind != CXType_Void) {
        const auto scalar = resource_scalar(returned);
        if (!scalar) {
            return std::unexpected(refuse(call, "a call of '" + name + "', which returns " + scalar.error() +
                                                    ", is not modeled by the resource program yet"));
        }
        result = *scalar;
    }

    const resource::Callee callee{usr, {}};
    auto known = std::ranges::find(program_.callees, callee);
    if (known == program_.callees.end()) {
        program_.callees.push_back(callee);
        known = program_.callees.end() - 1;
    }
    resource::Call node;
    node.callee = static_cast<std::uint32_t>(known - program_.callees.begin());
    if (summary != nullptr && !passed.empty()) {
        if (summary->pointer_parameters != passed.size() || !summary->logical_parameters.empty()) {
            return std::unexpected(
                resource_refusal(call, std::string(kCorrespondence),
                                 "the resource contract given of '" + name + "' is not of the parameters it declares"));
        }
        for (const Passed& pointer : passed) {
            node.pointers.push_back(pointer.pointer);
        }
    }
    std::optional<Value> value;
    if (result.has_value()) {
        const resource::LogicalVar target = fresh_logical(*result);
        const resource::LogicalVar saved = fresh_logical(*result);
        node.logical_results.push_back(target);
        node.saved.push_back(saved);
        value = Value{kernel::Term::variable(kernel::VarIndex{target.value}), *result};
    }
    emit(std::move(node), call);
    if (summary != nullptr && !passed.empty()) {
        // The versions and regions the call's instantiation numbers its own
        // from, which no operation and no object of the function has.
        for (std::uint32_t version = 0; version < resource_summary_versions(*summary); ++version) {
            fresh_version();
        }
        program_.regions += summary->regions + summary->fresh_regions;
        if (bound.empty()) {
            after_call(*summary, passed);
        } else {
            after_references(bound); // MEM-069
        }
    }
    return value;
}

} // namespace cppl::clangbridge::detail
