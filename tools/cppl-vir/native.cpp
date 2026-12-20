#include "abi_snapshot.hpp"
#include "binding.hpp"
#include "cppl/json/json.hpp"
#include "cppl/source/digest.hpp"
#include "cppl/source/location.hpp"
#include "decode.hpp"
#include "places.hpp"
#include "wire.hpp"

#include <algorithm>
#include <array>
#include <clang-c/Index.h>
#include <cstddef>
#include <map>
#include <memory>
#include <string>
#include <utility>
#include <vector>

// Standalone C17 and C++20 scalar adapter. The contract sidecar has no
// implementation fields. All declarations, bindings and expression types
// come from the Clang translation unit.
namespace cppl::interchange {
namespace {
using clangbridge::detail::bridge::children_of;
using clangbridge::detail::bridge::presumed_location;
using clangbridge::detail::bridge::take;
using detail::field;
using detail::require;
using json::Array;
using json::Value;

std::string scalar(CXType written) {
    const auto type = clang_getCanonicalType(written);
    require(clang_isVolatileQualifiedType(type) == 0, "volatile access is unsupported");
    if (type.kind == CXType_Bool)
        return "bool";
    const bool positive = type.kind == CXType_UInt || type.kind == CXType_ULong || type.kind == CXType_ULongLong;
    require(positive || type.kind == CXType_Int || type.kind == CXType_Long || type.kind == CXType_LongLong,
            "only by-value int, long, long long and Boolean types are supported");
    const auto bytes = clang_Type_getSizeOf(type);
    require(bytes == 4 || bytes == 8, "unsupported native integer width");
    return std::string(positive ? "u" : "i") + std::to_string(bytes * 8);
}

Value position(CXCursor cursor, const std::string& label) {
    source::SourceLocation where = presumed_location(clang_getCursorLocation(cursor));
    where.file = label;
    return location(where);
}

struct Body {
    std::string file;
    std::vector<CXCursor> parameters;
    std::size_t nodes = 0;

    Value lower(CXCursor cursor, std::size_t depth) {
        require(depth < 28 && ++nodes <= 512, "native expression budget exhausted");
        const auto kind = clang_getCursorKind(cursor);
        const auto type = scalar(clang_getCursorType(cursor));
        const auto children = children_of(cursor);
        if (kind == CXCursor_ParenExpr || kind == CXCursor_UnexposedExpr) {
            require(children.size() == 1 && type == scalar(clang_getCursorType(children.front())),
                    "unmodeled conversion or implicit expression");
            return lower(children.front(), depth + 1);
        }
        if (kind == CXCursor_DeclRefExpr) {
            const auto binding = clang_getCursorReferenced(cursor);
            require(
                std::ranges::any_of(
                    parameters, [binding](CXCursor parameter) { return clang_equalCursors(parameter, binding) != 0; }),
                "only reads of value parameters are supported");
            return take(clang_getCursorSpelling(binding));
        }
        if (kind == CXCursor_IntegerLiteral) {
            const std::unique_ptr<void, decltype(&clang_EvalResult_dispose)> value(clang_Cursor_Evaluate(cursor),
                                                                                   clang_EvalResult_dispose);
            require(value && clang_EvalResult_getKind(value.get()) == CXEval_Int, "invalid native literal");
            return Array{"literal", type,
                         clang_EvalResult_isUnsignedInt(value.get()) != 0
                             ? std::to_string(clang_EvalResult_getAsUnsigned(value.get()))
                             : std::to_string(clang_EvalResult_getAsLongLong(value.get()))};
        }
        if (kind == CXCursor_BinaryOperator && children.size() == 2) {
            static const std::map<CXBinaryOperatorKind, std::string> operators{
                {CXBinaryOperator_Add, "add"}, {CXBinaryOperator_Sub, "sub"}, {CXBinaryOperator_Mul, "mul"},
                {CXBinaryOperator_Div, "div"}, {CXBinaryOperator_Rem, "rem"}, {CXBinaryOperator_EQ, "eq"},
                {CXBinaryOperator_NE, "ne"},   {CXBinaryOperator_LT, "lt"},   {CXBinaryOperator_LE, "le"},
                {CXBinaryOperator_GT, "gt"},   {CXBinaryOperator_GE, "ge"}};
            const auto operation = operators.find(clang_getCursorBinaryOperatorKind(cursor));
            require(operation != operators.end(), "unsupported native binary operation");
            return Array{operation->second, lower(children.front(), depth + 1), lower(children.back(), depth + 1)};
        }
        if (kind == CXCursor_ConditionalOperator && children.size() == 3)
            return Array{"if", lower(children.front(), depth + 1), lower(children.at(1), depth + 1),
                         lower(children.back(), depth + 1)};
        throw json::Error("unsupported operation in native return expression");
    }

    Value returned(CXCursor block) {
        const auto statements = children_of(block);
        require(statements.size() == 1 && clang_getCursorKind(statements.front()) == CXCursor_ReturnStmt,
                "expected exactly one native return statement");
        const auto returns = children_of(statements.front());
        require(returns.size() == 1, "expected a scalar return value");
        return Array{"at", position(returns.front(), file), lower(returns.front(), 0)};
    }
};

Value declaration(CXCursor cursor, const Value& spec, const std::string& file, bool cpp, bool prototype) {
    require(clang_getCursorKind(cursor) == CXCursor_FunctionDecl && clang_Cursor_isVariadic(cursor) == 0 &&
                clang_getCursorType(cursor).kind == CXType_FunctionProto,
            "expected a non-variadic native function prototype or definition");
    const auto name = take(clang_getCursorSpelling(cursor));
    require(name == field(spec, "name").as_string(), "contract does not match native declaration");
    Body body{file, {}};
    Array params;
    Value returned;
    for (const auto child : children_of(cursor)) {
        const auto kind = clang_getCursorKind(child);
        if (kind == CXCursor_ParmDecl) {
            require(children_of(child).empty(), "unsupported parameter attributes or defaults");
            body.parameters.push_back(child);
            params.emplace_back(Array{take(clang_getCursorSpelling(child)), scalar(clang_getCursorType(child))});
        } else if (kind == CXCursor_CompoundStmt && returned.is_null()) {
            returned = body.returned(child);
        } else {
            throw json::Error("unmodeled native attribute, signature or statement");
        }
    }
    const bool definition = clang_isCursorDefinition(cursor) != 0;
    require(definition != returned.is_null(), "missing or ambiguous native body");
    Value entry = json::Object{{"name", name},
                               {"params", params},
                               {"at", position(cursor, file)},
                               {"returns", scalar(clang_getCursorResultType(cursor))},
                               {"requires", field(spec, "requires")},
                               {"ensures", field(spec, "ensures")}};
    if (definition || prototype)
        detail::fields(spec, {"name", "requires", "ensures"});
    else
        detail::fields(spec, {"name", "requires", "ensures", "trust"});
    if (definition) {
        entry.set("kind", "function");
        entry.set("body", returned);
    } else {
        entry.set("kind", "external");
        entry.set("abi", cpp ? "C++" : "C");
        entry.set("trust", prototype ? Value("unverified") : field(spec, "trust"));
    }
    return entry;
}

} // namespace

json::Value native_module(const std::string& code, const std::string& file, const Value& contracts, bool cpp,
                          NativeIdentity* identity) {
    detail::fields(contracts, {"module", "contracts", "imports", "obligations"});
    const auto& specs = field(contracts, "contracts").as_array();
    const std::unique_ptr<void, decltype(&clang_disposeIndex)> index(clang_createIndex(1, 0), clang_disposeIndex);
    require(index != nullptr, "Clang index creation failed");
    CXUnsavedFile source{cpp ? "input.cpp" : "input.c", code.c_str(), static_cast<unsigned long>(code.size())};
    const std::array args{"-x", cpp ? "c++" : "c", cpp ? "-std=c++20" : "-std=c17", "-nostdinc", "-Werror"};
    const std::unique_ptr<CXTranslationUnitImpl, decltype(&clang_disposeTranslationUnit)> unit(
        clang_parseTranslationUnit(index.get(), source.Filename, args.data(), static_cast<int>(args.size()), &source, 1,
                                   CXTranslationUnit_None),
        clang_disposeTranslationUnit);
    require(unit != nullptr && clang_getNumDiagnostics(unit.get()) == 0, "Clang rejected the native input");
    const auto functions = children_of(clang_getTranslationUnitCursor(unit.get()));
    require(functions.size() == specs.size() && specs.size() <= 64, "native declaration inventory mismatch");
    Array entries;
    if (identity) {
        const std::unique_ptr<CXTargetInfoImpl, decltype(&clang_TargetInfo_dispose)> target(
            clang_getTranslationUnitTargetInfo(unit.get()), clang_TargetInfo_dispose);
        require(target && !functions.empty(), "missing native target or functions");
        identity->target = take(clang_TargetInfo_getTriple(target.get()));
        identity->compiler = take(clang_getClangVersion());
        require(!identity->target.empty() && !identity->compiler.empty(), "unknown native compiler or target");
    }
    const bool prototypes = identity && identity->role == NativeRole::Prototypes;
    for (const auto function : functions) {
        if (identity)
            require((clang_isCursorDefinition(function) != 0) != prototypes,
                    prototypes ? "FFI contracts require prototypes only" : "binding requires definitions");
        entries.push_back(declaration(function, specs.at(entries.size()), file, cpp, prototypes));
        if (identity) {
            require(clang_getCursorLinkage(function) == CXLinkage_External &&
                        clang_Cursor_isFunctionInlined(function) == 0,
                    "expected non-inline externally visible functions");
            const auto symbol = take(clang_Cursor_getMangling(function));
            const auto name = field(contracts, "module").as_string() + "/" + field(entries.back(), "name").as_string();
            // FFI-001, TUBOUND-004. Clang's C linkage name does not
            // distinguish prototypes, even for different return types.
            const auto signature = clangbridge::detail::AbiSnapshot{}.interface_type(function);
            require(!symbol.empty() && signature &&
                        identity->symbols.emplace(name, NativeSymbol{symbol, signature->to_hex()}).second,
                    "missing or ambiguous native symbol");
        }
    }
    for (const auto& obligation : field(contracts, "obligations").as_array()) {
        require(field(obligation, "kind").as_string() == "obligation", "expected an explicit obligation");
        entries.push_back(obligation);
    }
    return json::Object{{"format", "cppl-vir-1"},
                        {"module", field(contracts, "module")},
                        {"frontend", cpp ? "cpp20" : "c17"},
                        {"semantics", semantics()},
                        {"capabilities", Array{"machine", "math", "branches", "contracts", "foreign", "assumptions",
                                               "laws", "imports"}},
                        {"unsupported", Array{"memory", "calls", "exceptions", "floating"}},
                        {"types", json::Object{}},
                        {"imports", field(contracts, "imports")},
                        {"declarations", std::move(entries)}};
}

} // namespace cppl::interchange
