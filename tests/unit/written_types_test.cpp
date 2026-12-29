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
#include "cppl/source/refinement_index.hpp"
#include "cppl/testing/test.hpp"
#include "refinement_scope.hpp"
#include "refinements.hpp"
#include "resource_objects_support.hpp"
#include "written_types.hpp"

#include <array>
#include <clang-c/Index.h>
#include <cstddef>
#include <cstdint>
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
                                     "extern decltype(no_pointer) computed_object;\n"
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

// The arguments of an alias template are its own, and libclang gives the class
// for the type such a template names, so the element of a sequence is read where
// the alias template is written: at the declaration.
CPPL_TEST(what_a_sequence_holds_is_read_as_it_is_written) {
    constexpr std::string_view kSequences =
        "using Ordered = unsigned;\n"
        "template <class T, class A = int> struct Sequence {};\n"
        "template <class> using Words = Sequence<Ordered>;\n"
        "template <class T> using Listed = Sequence<T>;\n"
        "template <class, class T> using Second = Sequence<T>;\n"
        "template <int, template <class> class, class T> using Third = Sequence<T>;\n"
        "template <class T> using Again = Third<0, Listed, T>;\n"
        "template <int, class... T> using Packed = Sequence<T...>;\n"
        "template <class T> using Constant = Sequence<const T>;\n"
        "template <class T> using Shared = Sequence<volatile T>;\n"
        "template <class T> using Formed = Sequence<T*>;\n"
        "template <class T = Ordered> using Defaulted = Sequence<T>;\n"
        "template <class T> struct Family { using Row = Sequence<Ordered>; };\n"
        "using Named = Words<int>;\n"
        "extern Sequence<Ordered> plain;\n"
        "extern const Named& by_alias;\n"
        "extern Words<int> by_template;\n"
        "extern Listed<Ordered> by_argument;\n"
        "extern Second<unsigned, Ordered> by_second_argument;\n"
        "extern Third<0, Listed, Ordered> by_third_argument;\n"
        "extern Again<Ordered> by_two_templates;\n"
        "extern Packed<0, Ordered, int> by_a_pack;\n"
        "extern Constant<Ordered> of_constants;\n"
        "extern Family<int>::Row by_member;\n"
        "extern Shared<Ordered> of_volatiles;\n"
        "extern Formed<Ordered> of_pointers;\n"
        "extern Defaulted<> by_default;\n"
        "extern decltype(plain) computed;\n"
        "extern decltype(by_second_argument) computed_by_template;\n"
        "extern decltype((by_second_argument)) computed_by_expression;\n"
        "extern decltype(Second<unsigned, Ordered>()) computed_by_construction;\n"
        "extern decltype(sizeof(int) == 4 ? by_second_argument : by_second_argument) computed_by_choice;\n"
        "Second<unsigned, Ordered> made();\n"
        "extern decltype(made()) computed_by_call;\n"
        "namespace own { template <class, class T> using Sequence = ::Sequence<T>; }\n"
        "own::Sequence<unsigned, Ordered> made_by_name();\n"
        "struct Holder { Second<unsigned, Ordered> stated; static own::Sequence<unsigned, Ordered> several(); };\n"
        "extern decltype(Holder::stated) computed_by_scoped_name;\n"
        "extern decltype(Holder::several()) computed_by_scoped_call;\n"
        "auto made_by_auto() { return Sequence<Ordered>(); }\n"
        "namespace std {\n"
        "template <class T> struct Choice { using type = Sequence<T>; };\n"
        "template <class T> using Chosen = typename Choice<T>::type;\n"
        "template <class T> Chosen<T> choose(T value);\n"
        "template <class T> Chosen<T> choose_from(Sequence<T> values);\n"
        "}\n"
        "Second<unsigned, Ordered> taken(Second<unsigned, Ordered> given) {\n"
        "    auto copied = given;\n"
        "    const auto returned = made();\n"
        "    auto returned_by_name = made_by_name();\n"
        "    auto returned_by_auto = made_by_auto();\n"
        "    auto returned_by_library = std::choose<Ordered>(1u);\n"
        "    auto returned_of_a_sequence = std::choose_from(given);\n"
        "    auto constructed = Sequence<Ordered>();\n"
        "    auto constructed_by_template = Second<unsigned, Ordered>();\n"
        "    auto constructed_by_copy = Second<unsigned, Ordered>(given);\n"
        "    auto chosen = sizeof(int) == 4 ? given : copied;\n"
        "    return copied;\n"
        "}\n"
        "extern Ordered no_sequence;\n";
    constexpr std::array kHeld = {
        Designated{"plain", "Ordered"},
        Designated{"by_alias", "Ordered"},
        Designated{"by_template", "Ordered"},
        Designated{"by_argument", "Ordered"},
        Designated{"by_second_argument", "Ordered"},
        Designated{"by_third_argument", "Ordered"},
        Designated{"by_two_templates", "Ordered"},
        Designated{"by_a_pack", "Ordered"},
        Designated{"of_constants", "Ordered"},
        Designated{"by_member", "Ordered"},
        Designated{"of_volatiles", ""},
        Designated{"of_pointers", ""},
        Designated{"by_default", ""},
        Designated{"computed", "Ordered"},
        Designated{"computed_by_template", "Ordered"},
        Designated{"computed_by_expression", "Ordered"},
        Designated{"computed_by_construction", "Ordered"},
        Designated{"computed_by_choice", ""},
        Designated{"computed_by_call", "Ordered"},
        Designated{"computed_by_scoped_name", "Ordered"},
        Designated{"computed_by_scoped_call", "Ordered"},
        Designated{"copied", "Ordered"},
        Designated{"returned", "Ordered"},
        Designated{"returned_by_name", "Ordered"},
        Designated{"returned_by_auto", "Ordered"},
        Designated{"returned_by_library", "unsigned int"},
        Designated{"returned_of_a_sequence", ""},
        Designated{"constructed", "Ordered"},
        Designated{"constructed_by_template", "Ordered"},
        Designated{"constructed_by_copy", "Ordered"},
        Designated{"chosen", ""},
        Designated{"no_sequence", ""},
    };
    for (const std::string_view standard : kStandards) {
        const Unit unit(kSequences, standard);
        for (const auto& [name, spelling] : kHeld) {
            const CXCursor owner = variable(unit, name);
            const CXType element = detail::written_element_type(owner, clang_getCursorType(owner)).type;
            const std::string shown =
                element.kind == CXType_Invalid ? std::string() : spelled(clang_getTypeSpelling(element));
            if (shown != spelling) {
                testing::fail(__FILE__, __LINE__,
                              std::string(name) + " holds '" + std::string(spelling) + "', read as '" + shown +
                                  "' in " + std::string(standard));
            }
        }
        // Without the declaration nothing leads to the alias template, and the
        // class states what it holds.
        const CXType written = clang_getCursorType(variable(unit, "by_template"));
        const detail::WrittenType element = detail::written_element_type(clang_getNullCursor(), written);
        CPPL_CHECK(clang_Cursor_isNull(element.owner) != 0);
        CPPL_CHECK_EQ(spelled(clang_getTypeSpelling(element.type)), std::string("unsigned int"));
    }
}

// The refinement of an element holds at the indices of the application that gives
// the element. An application in another argument, or of an alias whose type
// carries an attribute, which libclang passes over, is none of it (SPEC.md
// REFINE-015).
CPPL_TEST(the_indices_of_an_element_are_those_of_the_application_that_gives_it) {
    constexpr std::string_view kIndexed = "template <unsigned n> using Below = unsigned;\n"
                                          "template <class T> struct Sequence {};\n"
                                          "template <class T> using Listed = Sequence<T>;\n"
                                          "template <class, class T> using Second = Sequence<T>;\n"
                                          "using Nines = Sequence<Below<9u>>;\n"
                                          "using Marked = Below<7u> [[clang::annotate_type(\"marked\")]];\n"
                                          "extern Sequence<Below<3u>> plain;\n"
                                          "extern Listed<Below<4u>> by_argument;\n"
                                          "extern Nines by_pattern;\n"
                                          "extern Second<Below<1u>, Marked> behind_an_attribute;\n"
                                          "extern Second<Below<1u>, Below<2u>> of_two;\n";
    const std::vector<clangbridge::Selection::Refinement> declared{
        {.name = "Below", .probe = "__cppl_refine_Below", .index_count = 1, .alias_offset = kIndexed.find("Below")}};
    const detail::RefinementScope known{declared, {}};
    struct Indexed {
        std::string_view variable;
        std::uint64_t index; // 0 where none is read
    };
    constexpr std::array kIndices = {
        Indexed{"plain", 3},  Indexed{"by_argument", 4}, Indexed{"by_pattern", 9}, Indexed{"behind_an_attribute", 0},
        Indexed{"of_two", 0},
    };
    for (const std::string_view standard : kStandards) {
        const Unit unit(kIndexed, standard);
        for (const auto& [name, index] : kIndices) {
            const CXCursor owner = variable(unit, name);
            const auto element = detail::sequence_element(owner, clang_getCursorType(owner), &known);
            CPPL_CHECK_EQ(element.has_value(), index != 0);
            if (element) {
                CPPL_CHECK_EQ(element->refinements.size(), std::size_t{1});
                CPPL_CHECK(element->refinements.front().arguments ==
                           std::vector{source::RefinementIndex::from_unsigned(index)});
            }
        }
    }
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

// `decltype` is followed for the whole object of a sequence, as it is for what
// that holds, and is refused in every other type.
CPPL_TEST(a_refinement_behind_a_computed_type_is_found_or_refused) {
    const Unit unit(kSource, "c++20");
    const CXCursor alias = clang_getTypeDeclaration(clang_getCursorType(variable(unit, "no_pointer")));
    const std::vector<clangbridge::Selection::Refinement> declared{
        {.name = "Percentage", .probe = "__cppl_refine_Percentage", .alias_offset = detail::physical_offset(alias)}};
    const detail::RefinementScope known{declared, {}};

    const CXCursor computed = variable(unit, "computed_object");
    const auto refused = detail::refinements_of(computed, clang_getCursorType(computed), known);
    CPPL_CHECK(!refused.has_value());
    CPPL_CHECK_EQ(refused.error().message, detail::unfollowed_spelling(clang_getCursorType(computed)));

    const auto followed = detail::object_refinements(computed, known);
    CPPL_CHECK(followed.has_value());
    CPPL_CHECK_EQ(followed->size(), std::size_t{1});
    CPPL_CHECK_EQ(followed->front().name, std::string("Percentage"));
}
