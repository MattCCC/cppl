#include "cppl/source/location.hpp"
#include "places.hpp"

#include <clang-c/CXSourceLocation.h>
#include <clang-c/CXString.h>
#include <clang-c/Index.h>
#include <cstddef>
#include <optional>
#include <string>
#include <vector>

// What libclang reports of a cursor, a type and a location, read the one way
// every unit of the Clang bridge reads it (places.hpp).
namespace cppl::clangbridge::detail::bridge {

namespace {

class ScopedString {
  public:
    explicit ScopedString(CXString value) : value_(value) {}
    ~ScopedString() {
        clang_disposeString(value_);
    }

    ScopedString(const ScopedString&) = delete;
    ScopedString& operator=(const ScopedString&) = delete;
    ScopedString(ScopedString&&) = delete;
    ScopedString& operator=(ScopedString&&) = delete;

    [[nodiscard]] std::string str() const {
        const char* text = clang_getCString(value_);
        return text != nullptr ? std::string(text) : std::string();
    }

  private:
    CXString value_;
};

} // namespace

std::string take(CXString value) {
    return ScopedString(value).str();
}

source::SourceLocation presumed_location(CXSourceLocation location) {
    CXString file{};
    unsigned line = 0;
    unsigned column = 0;
    clang_getPresumedLocation(location, &file, &line, &column);

    source::SourceLocation result;
    result.file = take(file);
    result.line = line;
    result.column = column;
    return result;
}

std::vector<CXCursor> children_of(CXCursor cursor) {
    std::vector<CXCursor> children;
    clang_visitChildren(
        cursor,
        [](CXCursor child, CXCursor, CXClientData data) {
            static_cast<std::vector<CXCursor>*>(data)->push_back(child);
            return CXChildVisit_Continue;
        },
        &children);
    return children;
}

namespace {

// Whether the text of `cursor` ends with the brace that closes a class's body.
bool ends_its_body(CXCursor cursor) {
    CXTranslationUnit unit = clang_Cursor_getTranslationUnit(cursor);
    CXToken* tokens = nullptr;
    unsigned count = 0;
    clang_tokenize(unit, clang_getCursorExtent(cursor), &tokens, &count);
    const bool closed = count != 0 && take(clang_getTokenSpelling(unit, tokens[count - 1])) == "}";
    clang_disposeTokens(unit, tokens, count);
    return closed;
}

// Whether the class `definition` was instantiated from `pattern`, implicitly or
// by `template struct S<T>;`, and not written out as a specialization of its own.
// An implicit instantiation stands where its pattern does. An explicit one stands
// where it was requested, and no body of its own is written there; a macro that
// writes one out is taken to instantiate its pattern too, which only adds members.
bool instantiated_from(CXCursor definition, CXCursor pattern) {
    return clang_equalLocations(clang_getCursorLocation(definition), clang_getCursorLocation(pattern)) != 0 ||
           !ends_its_body(definition);
}

} // namespace

// A specialization of a class template instantiated from a pattern shows no member
// as a child, so its members are read from that pattern, which declares each of
// them; a specialization written out shows its own.
std::vector<CXCursor> class_members(CXCursor definition) {
    const CXCursor pattern = clang_getSpecializedCursorTemplate(definition);
    if (clang_Cursor_isNull(pattern) != 0 || !instantiated_from(definition, pattern)) {
        return children_of(definition);
    }
    std::vector<CXCursor> members = children_of(definition);
    const CXCursor written = clang_getCursorDefinition(pattern);
    for (const CXCursor member : children_of(clang_Cursor_isNull(written) != 0 ? pattern : written)) {
        members.push_back(member);
    }
    return members;
}

std::vector<CXCursor> record_methods(CXType record) {
    std::vector<CXCursor> methods;
    clang_visitCXXMethods(
        clang_getCanonicalType(record),
        [](CXCursor method, CXClientData data) {
            static_cast<std::vector<CXCursor>*>(data)->push_back(method);
            return CXVisit_Continue;
        },
        &methods);
    return methods;
}

CXCursor strip_parens(CXCursor cursor) {
    while (clang_getCursorKind(cursor) == CXCursor_UnexposedExpr || clang_getCursorKind(cursor) == CXCursor_ParenExpr) {
        const auto inner = children_of(cursor);
        if (inner.size() != 1)
            break;
        cursor = inner[0];
    }
    return cursor;
}

// A linkage specification declares what it holds into the scope that
// encloses it (C++ [dcl.link]): `namespace std` written inside an
// `extern "C++"` block, as a library header may first declare a class
// template, is the one namespace `std` of the translation unit.
CXCursor enclosing_scope(CXCursor cursor) {
    CXCursor parent = clang_getCursorSemanticParent(cursor);
    while (clang_getCursorKind(parent) == CXCursor_LinkageSpec) {
        parent = clang_getCursorSemanticParent(parent);
    }
    return parent;
}

std::string parameter_spelling(CXCursor parameter) {
    std::string spelling = take(clang_getCursorSpelling(parameter));
    const CXCursor function = clang_getCursorSemanticParent(parameter);
    const int count = clang_Cursor_getNumArguments(function);
    if (spelling.empty() || count < 2) {
        return spelling;
    }
    std::size_t shared = 0;
    std::optional<std::size_t> position;
    for (int index = 0; index < count; ++index) {
        const CXCursor sibling = clang_Cursor_getArgument(function, static_cast<unsigned>(index));
        if (take(clang_getCursorSpelling(sibling)) != spelling) {
            continue;
        }
        if (clang_equalCursors(sibling, parameter) != 0) {
            position = shared;
        }
        ++shared;
    }
    if (shared < 2 || !position.has_value()) {
        return spelling;
    }
    return spelling + "...[" + std::to_string(*position) + "]";
}

} // namespace cppl::clangbridge::detail::bridge
