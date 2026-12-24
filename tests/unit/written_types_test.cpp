// What the bridge reads of a type through the spelling it is written with
// (SPEC.md REFINE-004, REFINE-064).
//
// A refinement is an alias to Clang, so only the spelling of a type tells that
// one is named, and libclang does not lead from every spelling to the type it
// names: it gives no pointee for an alias of a pointer and none at all for the
// type of a construct that has none. Each case declares a variable and states
// how what it designates is spelled, or that it cannot be followed, so that a
// libclang which shows one otherwise fails here and not in a proof.
//
// SPEC: REFINE-004, REFINE-064

#include "access.hpp"
#include "cppl/clang/ast.hpp"
#include "cppl/clang/bridge.hpp"
#include "cppl/testing/test.hpp"
#include "refinement_scope.hpp"
#include "refinements.hpp"
#include "resource_objects_support.hpp"

#include <array>
#include <clang-c/Index.h>
#include <string>
#include <string_view>
#include <vector>

using namespace cppl;
using namespace resource_objects_test;

namespace {

namespace detail = clangbridge::detail;

constexpr std::string_view kSource = "struct Pair { unsigned a; unsigned b; };\n"
                                     "using Ordered = Pair;\n"
                                     "using Handle = Ordered*;\n"
                                     "using Again = const Handle;\n"
                                     "typedef Ordered* OldHandle;\n"
                                     "using Row = Ordered[4];\n"
                                     "template <class> using Pattern = Ordered*;\n"
                                     "template <class T> using Pointer = T*;\n"
                                     "template <class, class T> using View = const T*;\n"
                                     "template <class T> using Shared = volatile T*;\n"
                                     "template <class T> using Reference = T&;\n"
                                     "template <class T> using Indirect = T**;\n"
                                     "template <class T> struct Held { using type = T*; using row = T[4]; };\n"
                                     "namespace hidden { using Pair = ::Pair; }\n"
                                     "namespace user { using hidden::Pair; extern Pair* same_name; }\n"
                                     "extern Pair* plain;\n"
                                     "extern Ordered* written_out;\n"
                                     "extern Handle by_alias;\n"
                                     "extern Again by_two_aliases;\n"
                                     "extern OldHandle by_typedef;\n"
                                     "extern Row* to_a_row;\n"
                                     "extern Pattern<int> by_pattern;\n"
                                     "extern Pointer<Ordered> by_argument;\n"
                                     "extern View<int, Ordered> by_second_argument;\n"
                                     "extern Shared<Ordered> of_a_volatile;\n"
                                     "extern Held<Ordered>::type by_member;\n"
                                     "extern Indirect<Ordered> formed;\n"
                                     "extern Row row;\n"
                                     "extern Held<Ordered>::row member_row;\n"
                                     "extern decltype(row) computed_row;\n"
                                     "extern decltype(static_cast<Ordered*>(nullptr)) computed;\n"
                                     "extern Ordered no_pointer;\n"
                                     "extern Ordered& reference;\n"
                                     "extern Reference<Ordered> reference_by_argument;\n";

CXCursor variable(const Unit& unit, std::string_view name) {
    struct Search {
        std::string_view name;
        CXCursor found;
    } search{name, clang_getNullCursor()};
    clang_visitChildren(
        clang_getTranslationUnitCursor(unit.translation_unit()),
        [](CXCursor cursor, CXCursor /*parent*/, CXClientData data) {
            auto* wanted = static_cast<Search*>(data);
            if (clang_getCursorKind(cursor) == CXCursor_VarDecl &&
                spelled(clang_getCursorSpelling(cursor)) == wanted->name) {
                wanted->found = cursor;
                return CXChildVisit_Break;
            }
            return CXChildVisit_Recurse;
        },
        &search);
    if (clang_Cursor_isNull(search.found) != 0) {
        testing::fail(__FILE__, __LINE__, "no such variable is declared: " + std::string(name));
    }
    return search.found;
}

struct Designated {
    std::string_view variable;
    std::string_view spelling; // empty where the spelling is not followed
};

} // namespace

CPPL_TEST(what_a_pointer_designates_is_read_as_it_is_written) {
    constexpr std::array kPointers = {
        Designated{"plain", "Pair"},
        Designated{"written_out", "Ordered"},
        Designated{"by_alias", "Ordered"},
        Designated{"by_two_aliases", "Ordered"},
        Designated{"by_typedef", "Ordered"},
        Designated{"to_a_row", "Row"},
        Designated{"by_pattern", "Ordered"},
        Designated{"by_argument", "Ordered"},
        Designated{"of_a_volatile", ""},
        Designated{"by_second_argument", "Ordered"},
        Designated{"computed", ""},
        Designated{"no_pointer", ""},
        Designated{"reference", ""},
        Designated{"by_member", "Pair"},
        Designated{"formed", ""},
    };
    for (const std::string_view standard : kStandards) {
        const Unit unit(kSource, standard);
        for (const auto& [name, spelling] : kPointers) {
            const CXType pointee = detail::written_pointee(clang_getCursorType(variable(unit, name)));
            const std::string shown =
                pointee.kind == CXType_Invalid ? std::string() : spelled(clang_getTypeSpelling(pointee));
            if (shown != spelling) {
                testing::fail(__FILE__, __LINE__,
                              std::string(name) + " designates '" + std::string(spelling) + "', read as '" + shown +
                                  "' in " + std::string(standard));
            }
        }
    }
}

CPPL_TEST(what_an_array_holds_is_read_as_it_is_written) {
    const Unit unit(kSource, "c++20");
    const auto held = [&unit](std::string_view name) {
        const CXType element = detail::written_array_element(clang_getCursorType(variable(unit, name)));
        return element.kind == CXType_Invalid ? std::string() : spelled(clang_getTypeSpelling(element));
    };
    CPPL_CHECK_EQ(held("row"), std::string("Ordered"));
    CPPL_CHECK_EQ(held("member_row"), std::string("Pair"));
    CPPL_CHECK(held("computed_row").empty());
}

CPPL_TEST(what_a_reference_refers_to_is_read_as_it_is_written) {
    const Unit unit(kSource, "c++20");
    for (const std::string_view name : {"reference", "reference_by_argument"}) {
        const CXType referent = detail::reference_value_type(clang_getCursorType(variable(unit, name)));
        CPPL_CHECK_EQ(spelled(clang_getTypeSpelling(referent)), std::string("Ordered"));
    }
    const CXType none = detail::reference_value_type(clang_getCursorType(variable(unit, "no_pointer")));
    CPPL_CHECK(none.kind == CXType_Invalid);
}

CPPL_TEST(a_type_that_may_hide_a_refinement_is_refused_and_a_missing_one_is_an_error) {
    const Unit unit(kSource, "c++20");
    const std::vector<clangbridge::Selection::Refinement> declared{{"Percentage", "__cppl_refine_Percentage"}};
    const detail::RefinementScope known{declared, {}};

    const CXCursor plain = variable(unit, "plain");
    const auto named = detail::refinements_of(plain, detail::written_pointee(clang_getCursorType(plain)), known);
    CPPL_CHECK(named.has_value() && named->empty());

    // `user::Pair` is `hidden::Pair`, which could be a refinement of `::Pair`.
    const CXCursor hidden = variable(unit, "same_name");
    const auto refused = detail::refinements_of(hidden, detail::written_pointee(clang_getCursorType(hidden)), known);
    CPPL_CHECK(!refused.has_value());
    CPPL_CHECK(refused.error().category == clangbridge::Category::UnsupportedSemantics);
    CPPL_CHECK_EQ(refused.error().message,
                  detail::unfollowed_spelling(detail::written_pointee(clang_getCursorType(hidden))));

    const auto missing = detail::refinements_of(plain, clang_getCursorResultType(plain), known);
    CPPL_CHECK(!missing.has_value());
    CPPL_CHECK(missing.error().category == clangbridge::Category::Internal);
}
