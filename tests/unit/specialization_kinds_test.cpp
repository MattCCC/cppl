// SPEC: TEMPLATE-001, TEMPLATE-003, DECLCOVER-027.
// Which specializations of a verified template the bridge hands on as
// instantiations of it: every one the unit instantiates, and no explicit
// specialization. An explicit specialization is a function the program writes.
// It is verified where it is marked, by its own declaration, and is an ordinary
// function where it is not, whatever its template arguments have in common
// with those of an instantiation.
#include "cppl/clang/ast.hpp"
#include "cppl/clang/bridge.hpp"
#include "cppl/testing/test.hpp"

#include <cstddef>
#include <initializer_list>
#include <string>
#include <string_view>
#include <utility>
#include <vector>

namespace {

using cppl::clangbridge::Function;
using cppl::clangbridge::ParseRequest;
using cppl::clangbridge::TranslationUnit;

// `width<2>` is the instantiation for an `int`, `width<'\2'>` an explicit
// specialization for a `char` of the same value.
constexpr std::string_view width = "template <auto V> unsigned long width() { return sizeof(V); }\n";
constexpr std::string_view narrow = "template <> unsigned long width<'\\2'>() { return 4ul; }\n";
constexpr std::string_view width_marker = "width() { return sizeof";
constexpr std::string_view narrow_marker = "width<'\\2'>() { return 4ul";

// A request that verifies what `content` declares where each of `markers`
// stands.
ParseRequest request_for(std::string content, std::initializer_list<std::string_view> markers) {
    ParseRequest request;
    request.path = "kinds.cpp";
    request.arguments = {"-x", "c++", "-std=c++20", "-nostdinc++", "--target=x86_64-unknown-linux-gnu"};
    request.content = std::move(content);
    for (const std::string_view marker : markers) {
        const std::size_t at = request.content->find(marker);
        if (at != std::string::npos) {
            request.selection.offsets.push_back(at);
            request.selection.verified_offsets.push_back(at);
        }
    }
    return request;
}

std::vector<const Function*> named(const TranslationUnit& unit, std::string_view name) {
    std::vector<const Function*> found;
    for (const Function& function : unit.functions) {
        if (function.name == name) {
            found.push_back(&function);
        }
    }
    return found;
}

} // namespace

// SPEC: TEMPLATE-003, DECLCOVER-027
CPPL_TEST(an_explicit_specialization_that_is_not_verified_is_no_instantiation) {
    const auto parsed = cppl::clangbridge::parse(request_for(
        std::string(width) + std::string(narrow) + "unsigned long both() { return width<2>() + width<'\\2'>(); }\n",
        {width_marker}));
    CPPL_CHECK(parsed.has_value());
    CPPL_CHECK(!parsed->has_errors);
    const auto widths = named(*parsed, "width");
    CPPL_CHECK_EQ(widths.size(), std::size_t{1});
    // The one handed on is the instantiation for the `int`.
    CPPL_CHECK(widths.front()->linkage_name.contains("Li2E"));
    CPPL_CHECK(!widths.front()->primary_usr.empty());
}

// SPEC: TEMPLATE-003, DECLCOVER-027. No expression of the program names the
// explicit specialization here: the body instantiated for `through<char>`
// does, which only Clang's indexer reports.
CPPL_TEST(an_explicit_specialization_an_instantiated_body_names_is_no_instantiation) {
    const auto parsed = cppl::clangbridge::parse(
        request_for(std::string(width) + std::string(narrow) +
                        "template <class T> unsigned long through() { return width<static_cast<T>(2)>(); }\n"
                        "unsigned long both() { return width<2>() + through<char>(); }\n",
                    {width_marker}));
    CPPL_CHECK(parsed.has_value());
    CPPL_CHECK(!parsed->has_errors);
    const auto widths = named(*parsed, "width");
    CPPL_CHECK_EQ(widths.size(), std::size_t{1});
    CPPL_CHECK(widths.front()->linkage_name.contains("Li2E"));
}

// SPEC: TEMPLATE-001, DECLCOVER-027. One marked `verified` is verified by its
// own declaration, where it stands, and the instantiation beside it by the
// template's.
CPPL_TEST(a_verified_explicit_specialization_is_verified_where_it_is_written) {
    const std::string content =
        std::string(width) + std::string(narrow) + "unsigned long both() { return width<2>() + width<'\\2'>(); }\n";
    const auto parsed = cppl::clangbridge::parse(request_for(content, {width_marker, narrow_marker}));
    CPPL_CHECK(parsed.has_value());
    CPPL_CHECK(!parsed->has_errors);
    const auto widths = named(*parsed, "width");
    CPPL_CHECK_EQ(widths.size(), std::size_t{2});
    const Function* instantiated = widths[0]->linkage_name.contains("Li2E") ? widths[0] : widths[1];
    const Function* written = instantiated == widths[0] ? widths[1] : widths[0];
    CPPL_CHECK(instantiated->linkage_name.contains("Li2E"));
    CPPL_CHECK(written->linkage_name.contains("Lc2E"));
    CPPL_CHECK_EQ(instantiated->analysis_offset, content.find(width_marker));
    CPPL_CHECK_EQ(written->analysis_offset, content.find(narrow_marker));
    CPPL_CHECK(instantiated->usr != written->usr);
}

// SPEC: TEMPLATE-003, DECLCOVER-027. A member of a class template the program
// specializes explicitly is such a function too.
CPPL_TEST(an_explicitly_specialized_member_that_is_not_verified_is_no_instantiation) {
    const auto parsed = cppl::clangbridge::parse(
        request_for("template <class T> struct Box { unsigned long size() { return sizeof(T); } };\n"
                    "template <> unsigned long Box<char>::size() { return 4ul; }\n"
                    "unsigned long both() { Box<int> wide; Box<char> small; return wide.size() + small.size(); }\n",
                    {"size() { return sizeof"}));
    CPPL_CHECK(parsed.has_value());
    CPPL_CHECK(!parsed->has_errors);
    const auto sizes = named(*parsed, "size");
    CPPL_CHECK_EQ(sizes.size(), std::size_t{1});
    CPPL_CHECK(sizes.front()->linkage_name.contains("BoxIiE"));
}

// SPEC: TEMPLATE-001. What the program does not write is an instantiation
// wherever Clang places it: a member template's specialization stands at the
// definition written outside the class, which is no declaration of the member
// it was instantiated from, and is verified all the same. A member of a class
// the program instantiates explicitly stands in that class, where the walk of
// the program's declarations meets it, at the place of the template's member.
CPPL_TEST(an_instantiation_is_verified_wherever_it_stands) {
    const auto apart = cppl::clangbridge::parse(
        request_for("template <class T> struct Box { template <class U> unsigned long both(U); };\n"
                    "template <class T> template <class U> unsigned long Box<T>::both(U) { return sizeof(T); }\n"
                    "unsigned long use() { Box<int> box; return box.both('a'); }\n",
                    {"both(U);", "both(U) { return sizeof"}));
    CPPL_CHECK(apart.has_value());
    CPPL_CHECK(!apart->has_errors);
    CPPL_CHECK_EQ(named(*apart, "both").size(), std::size_t{1});

    const auto instantiated = cppl::clangbridge::parse(
        request_for("template <class T> struct Box { unsigned long size() { return sizeof(T); } };\n"
                    "template struct Box<int>;\n"
                    "unsigned long use() { Box<int> box; return box.size(); }\n",
                    {"size() { return sizeof"}));
    CPPL_CHECK(instantiated.has_value());
    CPPL_CHECK(!instantiated->has_errors);
    const auto sizes = named(*instantiated, "size");
    CPPL_CHECK_EQ(sizes.size(), std::size_t{1});
    CPPL_CHECK(sizes.front()->linkage_name.contains("BoxIiE"));
}
