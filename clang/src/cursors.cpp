#include "cppl/source/location.hpp"
#include "places.hpp"

#include <algorithm>
#include <clang-c/CXSourceLocation.h>
#include <clang-c/CXString.h>
#include <clang-c/Index.h>
#include <cstddef>
#include <expected>
#include <optional>
#include <string>
#include <utility>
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

// How many bases deep a chain of prefix bases is followed.
constexpr unsigned kMaxPrefixDepth = 8;

// The data members `record` declares itself, in declaration order. An unnamed
// bit-field is not a member ([class.bit]): it holds no value, an aggregate
// initializer skips it and a copy need not copy it, so it is left out, and the
// members are numbered as C++ numbers them.
std::vector<CXCursor> own_fields(CXType record) {
    std::vector<CXCursor> fields;
    clang_Type_visitFields(
        clang_getCanonicalType(record),
        [](CXCursor field, CXClientData data) {
            if (clang_Cursor_isBitField(field) == 0 || !take(clang_getCursorSpelling(field)).empty()) {
                static_cast<std::vector<CXCursor>*>(data)->push_back(field);
            }
            return CXVisit_Continue;
        },
        &fields);
    return fields;
}

// The base specifiers of `record`, in declaration order.
std::vector<CXCursor> bases_of(CXType record) {
    std::vector<CXCursor> bases;
    clang_visitCXXBaseClasses(
        clang_getCanonicalType(record),
        [](CXCursor base, CXClientData data) {
            static_cast<std::vector<CXCursor>*>(data)->push_back(base);
            return CXVisit_Continue;
        },
        &bases);
    return bases;
}

// Why the class `definition`, the base `name`, does not hold only data a base
// may hold as a prefix of its derived class's members, or nothing when it
// does: it is no template specialization, whose members a cursor walk does not
// see, and declares no constructor, destructor or virtual function, so
// creating, destroying and dispatching on an object of the derived class runs
// none of its code.
std::optional<std::string> not_data_only(CXCursor definition, const std::string& name) {
    if (clang_Cursor_isNull(clang_getSpecializedCursorTemplate(definition)) == 0) {
        return "its base '" + name + "' is a template specialization, whose members are not followed through a base";
    }
    bool plain = true;
    clang_visitChildren(
        definition,
        [](CXCursor child, CXCursor, CXClientData data) {
            const CXCursorKind kind = clang_getCursorKind(child);
            if (kind == CXCursor_Constructor || kind == CXCursor_Destructor || kind == CXCursor_FunctionTemplate ||
                (kind == CXCursor_CXXMethod && clang_CXXMethod_isVirtual(child) != 0)) {
                *static_cast<bool*>(data) = false;
                return CXChildVisit_Break;
            }
            return CXChildVisit_Continue;
        },
        &plain);
    if (!plain) {
        return "its base '" + name +
               "' declares a constructor, a destructor, a member template or a virtual function, which creating, "
               "destroying or dispatching on the object may run";
    }
    return std::nullopt;
}

// Whether the class `definition` declares a virtual function, so an object of
// it is polymorphic.
bool declares_virtual(CXCursor definition) {
    bool found = false;
    clang_visitChildren(
        definition,
        [](CXCursor child, CXCursor, CXClientData data) {
            const CXCursorKind kind = clang_getCursorKind(child);
            if ((kind == CXCursor_CXXMethod || kind == CXCursor_Destructor) && clang_CXXMethod_isVirtual(child) != 0) {
                *static_cast<bool*>(data) = true;
                return CXChildVisit_Break;
            }
            return CXChildVisit_Continue;
        },
        &found);
    return found;
}

// The data members of `record` with those of its prefix base before them, at
// most `depth` bases deep, or why its bases are not such a chain.
std::expected<std::vector<CXCursor>, std::string> prefixed_fields(CXType record, unsigned depth) {
    const CXType canonical = clang_getCanonicalType(record);
    const std::vector<CXCursor> bases = bases_of(canonical);
    std::vector<CXCursor> fields;
    if (!bases.empty()) {
        const CXType base = clang_getCanonicalType(clang_getCursorType(bases.front()));
        const std::string name = take(clang_getTypeSpelling(base));
        if (bases.size() != 1) {
            return std::unexpected(std::string("it has more than one base, whose subobjects are not modeled"));
        }
        if (depth == 0) {
            return std::unexpected(std::string("it derives through more bases than are followed"));
        }
        if (clang_isVirtualBase(bases.front()) != 0) {
            return std::unexpected("its base '" + name +
                                   "' is virtual, a subobject shared with every other path to it");
        }
        const CXCursor declaration = clang_getTypeDeclaration(base);
        const CXCursor definition = clang_getCursorDefinition(declaration);
        const CXCursorKind kind = clang_getCursorKind(declaration);
        if (base.kind != CXType_Record || clang_Cursor_isNull(definition) != 0 ||
            (kind != CXCursor_StructDecl && kind != CXCursor_ClassDecl)) {
            return std::unexpected("its base '" + name + "' is not a class this implementation models");
        }
        if (std::optional<std::string> refused = not_data_only(definition, name)) {
            return std::unexpected(std::move(*refused));
        }
        std::expected<std::vector<CXCursor>, std::string> inherited = prefixed_fields(base, depth - 1);
        if (!inherited.has_value()) {
            return inherited;
        }
        fields = std::move(*inherited);
    }
    for (const CXCursor field : own_fields(canonical)) {
        fields.push_back(field);
    }
    return fields;
}

} // namespace

// A base whose members stand first among its derived class's own, so that a
// member of it is the same component of either (SPEC.md CLASS-015, C++
// [class.derived]): the only base of `record`, not virtual, of a class that is
// no union and holds only data (`not_data_only`), itself deriving from such a
// base or from none. `record` is no template specialization and declares no
// virtual function, so no dispatch reads the object, and no member of the
// chain has the name of another, so a name selects one member. Anything else
// is why `record` is refused where its base is asked for.
std::expected<CXType, std::string> prefix_base_of(CXType record) {
    const CXType canonical = clang_getCanonicalType(record);
    const std::vector<CXCursor> bases = bases_of(canonical);
    const CXCursor definition = clang_getCursorDefinition(clang_getTypeDeclaration(canonical));
    if (bases.empty() || clang_Cursor_isNull(definition) != 0) {
        return std::unexpected(std::string("it has no base this implementation models"));
    }
    if (clang_Cursor_isNull(clang_getSpecializedCursorTemplate(definition)) == 0) {
        return std::unexpected(
            std::string("it is a template specialization, whose members are not followed through a base"));
    }
    if (declares_virtual(definition)) {
        return std::unexpected(std::string("it declares a virtual function, so dispatch reads an object of it"));
    }
    const std::expected<std::vector<CXCursor>, std::string> fields = prefixed_fields(canonical, kMaxPrefixDepth);
    if (!fields.has_value()) {
        return std::unexpected(fields.error());
    }
    std::vector<std::string> names;
    for (const CXCursor field : *fields) {
        std::string name = take(clang_getCursorSpelling(field));
        if (!name.empty() && std::ranges::contains(names, name)) {
            return std::unexpected("its member '" + name +
                                   "' has the name of a member of its base, so the name selects no one member");
        }
        names.push_back(std::move(name));
    }
    return clang_getCanonicalType(clang_getCursorType(bases.front()));
}

std::optional<CXType> prefix_base(CXType record) {
    std::expected<CXType, std::string> base = prefix_base_of(record);
    return base.has_value() ? std::optional<CXType>{*base} : std::nullopt;
}

// This asks the type rather than walking the definition's cursor children,
// because an instantiated class template specialization has no children: Clang
// instantiates the members without exposing cursors for them, so a cursor walk
// reports a specialization as having no members at all (SPEC.md TEMPLATE-001).
// A record and an instantiation of a class template are the same kind of
// product here, so both are decomposed by the one route. A record deriving from
// a prefix base (`prefix_base`) has that base's members first, in its own
// order, so a member of the base is the same component of the base and of the
// derived class; any other base adds nothing here, and is refused where the
// record is decomposed (`record_has_base`).
std::vector<CXCursor> record_fields(CXType record) {
    if (prefix_base(record).has_value()) {
        if (std::expected<std::vector<CXCursor>, std::string> fields = prefixed_fields(record, kMaxPrefixDepth)) {
            return std::move(*fields);
        }
    }
    return own_fields(record);
}

// Whether converting an object of class `from` to class `to` is a conversion to
// a prefix base of its class (`prefix_base`), whose members are the object's
// first ones, at any depth of the chain.
bool prefix_upcast(CXType to, CXType from) {
    const CXCursor target = clang_getCanonicalCursor(clang_getTypeDeclaration(clang_getCanonicalType(to)));
    CXType at = clang_getCanonicalType(from);
    for (unsigned depth = 0; depth < kMaxPrefixDepth && at.kind == CXType_Record; ++depth) {
        const std::optional<CXType> base = prefix_base(at);
        if (!base.has_value()) {
            return false;
        }
        if (clang_equalCursors(clang_getCanonicalCursor(clang_getTypeDeclaration(*base)), target) != 0) {
            return true;
        }
        at = *base;
    }
    return false;
}

// The object `cursor` converts to a prefix base of its class, when it is that
// conversion, which Clang leaves implicit beneath a member access, an argument
// or a cast to a reference to the base.
std::optional<CXCursor> upcast_operand(CXCursor cursor) {
    while (clang_getCursorKind(cursor) == CXCursor_ParenExpr) {
        const std::vector<CXCursor> inner = children_of(cursor);
        if (inner.size() != 1) {
            return std::nullopt;
        }
        cursor = inner[0];
    }
    if (clang_getCursorKind(cursor) != CXCursor_UnexposedExpr) {
        return std::nullopt;
    }
    const std::vector<CXCursor> inner = children_of(cursor);
    if (inner.size() != 1 || !prefix_upcast(clang_getCursorType(cursor), clang_getCursorType(inner[0]))) {
        return std::nullopt;
    }
    return inner[0];
}

// The derived object an argument hands on as a prefix base of its class, by
// that conversion beneath any parentheses, implicit nodes and casts to a
// reference to the base around it.
std::optional<CXCursor> handed_upcast(CXCursor argument) {
    for (unsigned depth = 0; depth < kMaxPrefixDepth; ++depth) {
        if (std::optional<CXCursor> derived = upcast_operand(argument)) {
            return derived;
        }
        const CXCursorKind kind = clang_getCursorKind(argument);
        if (kind != CXCursor_ParenExpr && kind != CXCursor_UnexposedExpr && kind != CXCursor_CStyleCastExpr &&
            kind != CXCursor_CXXStaticCastExpr) {
            return std::nullopt;
        }
        const std::vector<CXCursor> inner = children_of(argument);
        const auto operand = std::ranges::find_if(
            inner, [](CXCursor child) { return clang_isExpression(clang_getCursorKind(child)) != 0; });
        if (operand == inner.end()) {
            return std::nullopt;
        }
        argument = *operand;
    }
    return std::nullopt;
}

// A base carries state that `record_fields` does not report, so a record with
// one is not decomposed by its members alone. Asking the type matters for the
// same reason: an instantiation exposes no base-specifier cursor either, so a
// cursor walk would report a derived specialization as having no base and would
// silently model it as its own members (AGENTS.md 8).
bool record_has_base(CXType record) {
    unsigned bases = 0;
    clang_visitCXXBaseClasses(
        clang_getCanonicalType(record),
        [](CXCursor, CXClientData data) {
            ++*static_cast<unsigned*>(data);
            return CXVisit_Break;
        },
        &bases);
    return bases != 0;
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
