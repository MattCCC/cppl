#include "object_parts.hpp"

#include "places.hpp"

#include <clang-c/Index.h>
#include <optional>
#include <vector>

namespace cppl::clangbridge::detail {

using bridge::children_of;

std::optional<CXType> record_type(CXType type) {
    CXType canonical = clang_getCanonicalType(type);
    for (unsigned depth = 0; canonical.kind == CXType_ConstantArray && depth < kMaxExpressionDepth; ++depth) {
        canonical = clang_getCanonicalType(clang_getArrayElementType(canonical));
    }
    return canonical.kind == CXType_Record ? std::optional<CXType>(canonical) : std::nullopt;
}

std::optional<CXCursor> class_of(CXType type) {
    const std::optional<CXType> record = record_type(type);
    if (!record.has_value()) {
        return std::nullopt;
    }
    const CXCursor declaration = clang_getTypeDeclaration(*record);
    const CXCursor definition = clang_getCursorDefinition(declaration);
    return clang_Cursor_isNull(definition) == 0 ? definition : declaration;
}

std::vector<CXCursor> parts_of(CXType record) {
    std::vector<CXCursor> parts;
    const auto collect = [](CXCursor part, CXClientData data) {
        static_cast<std::vector<CXCursor>*>(data)->push_back(part);
        return CXVisit_Continue;
    };
    clang_Type_visitFields(record, collect, &parts);
    clang_visitCXXBaseClasses(record, collect, &parts);
    return parts;
}

std::vector<CXCursor> special_members(CXType record) {
    std::vector<CXCursor> members;
    clang_visitCXXMethods(
        record,
        [](CXCursor method, CXClientData data) {
            const CXCursorKind kind = clang_getCursorKind(method);
            if (kind == CXCursor_Constructor || kind == CXCursor_Destructor) {
                static_cast<std::vector<CXCursor>*>(data)->push_back(method);
            }
            return CXVisit_Continue;
        },
        &members);
    return members;
}

void member_initializers(CXType type, std::vector<CXCursor>& found, unsigned depth) {
    const std::optional<CXType> record = record_type(type);
    if (!record.has_value() || depth > kMaxExpressionDepth) {
        return;
    }
    for (const CXCursor part : parts_of(*record)) {
        if (clang_getCursorKind(part) == CXCursor_FieldDecl) {
            for (const CXCursor initializer : children_of(part)) {
                if (clang_isExpression(clang_getCursorKind(initializer)) != 0) {
                    found.push_back(initializer);
                }
            }
        }
        member_initializers(clang_getCursorType(part), found, depth + 1);
    }
}

} // namespace cppl::clangbridge::detail
