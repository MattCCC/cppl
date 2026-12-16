#include "library_destruction.hpp"

#include "call_objects.hpp"
#include "places.hpp"
#include "types.hpp"

#include <algorithm>
#include <array>
#include <clang-c/CXSourceLocation.h>
#include <clang-c/Index.h>
#include <functional>
#include <optional>
#include <ranges>
#include <string>
#include <string_view>
#include <utility>
#include <vector>

// The destruction of the standard library's classes that own objects of the
// types they are instantiated with. The C++ standard states what it runs: a
// container destroys its elements and returns its storage through its
// allocator ([container.reqmts]), an adaptor destroys its container
// ([container.adaptors]), and `std::unique_ptr` calls its deleter on what it
// owns ([unique.ptr.single.dtor]). With `std::allocator` and
// `std::default_delete` that is the destruction of the elements and of the
// function objects stored beside them, and nothing else of the program's, so a
// parameter of such a type that holds none of the program's destructors ends
// its lifetime without running any (SPEC.md CLASS-020).
//
// Any other library class is not answered here. `std::shared_ptr`,
// `std::function` and `std::any` erase the type they hold, a lock or a thread
// acts on what another object shares, and an allocator or a deleter of the
// program's is the program's code.
namespace cppl::clangbridge::detail {

using bridge::children_of;
using bridge::take;

namespace {

// Each owning class template, and where its allocator stands among its
// arguments; an adaptor has none of its own.
struct Owning {
    std::string_view name;
    std::optional<unsigned> allocator;
};

constexpr std::array kOwning{
    Owning{"vector", 1},
    Owning{"deque", 1},
    Owning{"list", 1},
    Owning{"forward_list", 1},
    Owning{"basic_string", 2},
    Owning{"set", 2},
    Owning{"multiset", 2},
    Owning{"map", 3},
    Owning{"multimap", 3},
    Owning{"unordered_set", 3},
    Owning{"unordered_multiset", 3},
    Owning{"unordered_map", 4},
    Owning{"unordered_multimap", 4},
    Owning{"stack", std::nullopt},
    Owning{"queue", std::nullopt},
    Owning{"priority_queue", std::nullopt},
};

// The exception classes, each of which owns the library's own message, if it
// holds anything ([std.exceptions], [bad.alloc], [bad.exception]).
constexpr std::array<std::string_view, 20> kExceptions{
    "exception",     "bad_alloc",    "bad_cast",          "bad_typeid",          "bad_exception",
    "logic_error",   "domain_error", "invalid_argument",  "length_error",        "out_of_range",
    "runtime_error", "range_error",  "overflow_error",    "underflow_error",     "bad_array_new_length",
    "bad_weak_ptr",  "format_error", "bad_function_call", "bad_optional_access", "bad_variant_access"};

// Whether `declaration` is the library's own rather than a specialization the
// program gives ([namespace.std]). One nothing has instantiated yet has no
// definition, and is placed where the template it would come from is.
bool defined_by_library(CXCursor declaration) {
    const CXCursor definition = clang_getCursorDefinition(declaration);
    const CXCursor written = clang_Cursor_isNull(definition) != 0 ? declaration : definition;
    return declared_in_std(written) && clang_Location_isInSystemHeader(clang_getCursorLocation(written)) != 0;
}

bool library_template(CXType type, std::string_view name) {
    const CXType canonical = clang_getCanonicalType(type);
    return canonical.kind == CXType_Record && is_standard_template(canonical, name) &&
           defined_by_library(clang_getTypeDeclaration(canonical));
}

// What `delete` finds in a class or a base of it ([expr.delete]): a virtual
// destructor, which a class derived from it may override, and a deallocation
// function the class declares.
struct Deletion {
    bool overridable = false;
    bool deallocates = false;
};

void read_deletion(CXType type, Deletion& found, unsigned depth) {
    const CXCursor definition = clang_getCursorDefinition(clang_getTypeDeclaration(type));
    if (clang_Cursor_isNull(definition) != 0 || depth > kMaxPlaceDepth) {
        found.overridable = true;
        return;
    }
    clang_visitCXXMethods(
        type,
        [](CXCursor method, CXClientData data) {
            auto& deletion = *static_cast<Deletion*>(data);
            deletion.overridable = deletion.overridable || (clang_getCursorKind(method) == CXCursor_Destructor &&
                                                            clang_CXXMethod_isVirtual(method) != 0);
            deletion.deallocates =
                deletion.deallocates || take(clang_getCursorSpelling(method)).starts_with("operator delete");
            return CXVisit_Continue;
        },
        &found);
    std::vector<CXType> bases;
    clang_visitCXXBaseClasses(
        type,
        [](CXCursor base, CXClientData data) {
            static_cast<std::vector<CXType>*>(data)->push_back(clang_getCanonicalType(clang_getCursorType(base)));
            return CXVisit_Continue;
        },
        &bases);
    for (const CXType base : bases) {
        read_deletion(base, found, depth + 1);
    }
}

// Whether a `delete` of an object of class type `type` through a pointer to it
// may run what `type` does not show.
bool deletes_by_program(CXType type) {
    Deletion found;
    read_deletion(type, found, 0);
    const std::vector<CXCursor> members = children_of(clang_getCursorDefinition(clang_getTypeDeclaration(type)));
    const bool last = std::ranges::any_of(
        members, [](CXCursor child) { return clang_getCursorKind(child) == CXCursor_CXXFinalAttr; });
    return found.deallocates || (found.overridable && !last);
}

// The object type `type` names, through any array, of known extent or not.
CXType element_of(CXType type) {
    CXType element = clang_getCanonicalType(type);
    for (unsigned depth = 0;
         depth < kMaxPlaceDepth && (element.kind == CXType_ConstantArray || element.kind == CXType_IncompleteArray);
         ++depth) {
        element = clang_getCanonicalType(clang_getArrayElementType(element));
    }
    return element;
}

} // namespace

bool library_exception(CXType type) {
    type = clang_getCanonicalType(type);
    const CXCursor declaration = clang_getTypeDeclaration(type);
    return type.kind == CXType_Record && clang_Type_getNumTemplateArguments(type) < 1 &&
           defined_by_library(declaration) &&
           std::ranges::contains(kExceptions, take(clang_getCursorSpelling(declaration)));
}

std::optional<bool> library_destruction(CXType type, const std::function<bool(CXType)>& runs) {
    type = clang_getCanonicalType(type);
    if (type.kind != CXType_Record || !defined_by_library(clang_getTypeDeclaration(type))) {
        return std::nullopt;
    }
    const CXCursor declaration = clang_getTypeDeclaration(type);
    const int arguments = clang_Type_getNumTemplateArguments(type);
    if (arguments < 1) {
        return library_exception(type) ? std::optional<bool>(false) : std::nullopt;
    }
    if (is_standard_template(type, "unique_ptr")) {
        if (arguments != 2 || !library_template(clang_Type_getTemplateArgumentAsType(type, 1), "default_delete")) {
            return true;
        }
        const CXType owned = element_of(clang_Type_getTemplateArgumentAsType(type, 0));
        return runs(owned) || (owned.kind == CXType_Record && deletes_by_program(owned));
    }
    const auto owning =
        std::ranges::find_if(kOwning, [&](const Owning& known) { return is_standard_template(type, known.name); });
    if (owning == kOwning.end()) {
        return std::nullopt;
    }
    if (owning->allocator.has_value() &&
        (std::cmp_less_equal(arguments, *owning->allocator) ||
         !library_template(clang_Type_getTemplateArgumentAsType(type, *owning->allocator), "allocator"))) {
        return true;
    }
    return std::ranges::any_of(std::views::iota(0U, static_cast<unsigned>(arguments)), [&](unsigned at) {
        return owning->allocator != at && runs(clang_Type_getTemplateArgumentAsType(type, at));
    });
}

} // namespace cppl::clangbridge::detail
