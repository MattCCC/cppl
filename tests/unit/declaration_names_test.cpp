// SPEC: TEMPLATE-001, TEMPLATE-003, DECLCOVER-016, BIND-001.
// The name the bridge gives each declaration of one parse. Clang's USR is
// that name while one declaration of the unit carries it. It leaves out an
// `enable_if` attribute and a requires-clause and names two local classes of
// one name alike, so two declarations can carry one USR, and each must be
// named apart: every proof, every contract and every call is keyed by the
// name.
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
using cppl::clangbridge::TemplateArgument;
using cppl::clangbridge::TranslationUnit;

constexpr std::string_view positive = "int pick(int x) __attribute__((enable_if(x > 0, \"positive\"))) { return 1; }\n";
constexpr std::string_view other = "int pick(int x) __attribute__((enable_if(x <= 0, \"other\"))) { return 2; }\n";
constexpr std::string_view both = "int both() { return pick(3) + pick(-3); }\n";

constexpr std::string_view usr = "c:@F@pick#I#";
constexpr std::string_view positive_symbol = "_Z4pickUa9enable_ifIXgtfL0p_Li0EEEi";
constexpr std::string_view other_symbol = "_Z4pickUa9enable_ifIXlefL0p_Li0EEEi";

// A request that verifies every function `content` declares under `names`.
ParseRequest request_for(std::string content, std::initializer_list<std::string_view> names) {
    ParseRequest request;
    request.path = "names.cpp";
    request.arguments = {"-x", "c++", "-std=c++20", "-nostdinc++", "--target=x86_64-unknown-linux-gnu"};
    request.content = std::move(content);
    for (const std::string_view name : names) {
        for (std::size_t at = request.content->find(name); at != std::string::npos;
             at = request.content->find(name, at + 1)) {
            request.selection.offsets.push_back(at);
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

const Function* linked_as(const std::vector<const Function*>& functions, std::string_view symbol) {
    for (const Function* function : functions) {
        if (function->linkage_name == symbol) {
            return function;
        }
    }
    return nullptr;
}

} // namespace

// SPEC: TEMPLATE-003, DECLCOVER-016
CPPL_TEST(two_declarations_of_one_usr_are_named_apart) {
    const auto parsed = cppl::clangbridge::parse(
        request_for(std::string(positive) + std::string(other) + std::string(both), {"pick(int", "both("}));
    CPPL_CHECK(parsed.has_value());
    CPPL_CHECK(!parsed->has_errors);
    const auto picks = named(*parsed, "pick");
    CPPL_CHECK_EQ(picks.size(), std::size_t{2});
    const Function* first = linked_as(picks, positive_symbol);
    const Function* second = linked_as(picks, other_symbol);
    CPPL_CHECK(first != nullptr);
    CPPL_CHECK(second != nullptr);
    // The first the unit meets under the USR is named by it, the next by the
    // USR and the symbol it is linked as.
    CPPL_CHECK_EQ(first->usr, std::string(usr));
    CPPL_CHECK_EQ(second->usr, std::string(usr) + "@linked@" + std::string(other_symbol));
    // A declaration that shares its USR with no other is named by it alone.
    const Function* caller = parsed->find_by_name("both");
    CPPL_CHECK(caller != nullptr);
    CPPL_CHECK_EQ(caller->usr, std::string("c:@F@both#"));
}

// SPEC: TEMPLATE-003, BIND-003. A name is the unit's: the declaration another
// unit names by the USR and its symbol is named by the USR where it is the
// first, or the only one, this unit meets under it.
CPPL_TEST(a_declaration_is_named_within_its_unit) {
    const auto alone = cppl::clangbridge::parse(
        request_for(std::string(other) + "int both() { return pick(-3); }\n", {"pick(int", "both("}));
    CPPL_CHECK(alone.has_value());
    CPPL_CHECK(!alone->has_errors);
    const auto only = named(*alone, "pick");
    CPPL_CHECK_EQ(only.size(), std::size_t{1});
    CPPL_CHECK_EQ(only.front()->usr, std::string(usr));
    CPPL_CHECK_EQ(only.front()->linkage_name, std::string(other_symbol));

    const auto swapped = cppl::clangbridge::parse(
        request_for(std::string(other) + std::string(positive) + std::string(both), {"pick(int", "both("}));
    CPPL_CHECK(swapped.has_value());
    CPPL_CHECK(!swapped->has_errors);
    const auto picks = named(*swapped, "pick");
    CPPL_CHECK_EQ(picks.size(), std::size_t{2});
    const Function* first = linked_as(picks, other_symbol);
    const Function* second = linked_as(picks, positive_symbol);
    CPPL_CHECK(first != nullptr);
    CPPL_CHECK(second != nullptr);
    CPPL_CHECK_EQ(first->usr, std::string(usr));
    CPPL_CHECK_EQ(second->usr, std::string(usr) + "@linked@" + std::string(positive_symbol));
}

// SPEC: BIND-001, ABI-001. The scan of the erased runtime text is another
// parse, which names no declaration as the verifying one did: a definition is
// the one a name means where it is linked as the symbol recorded with it.
CPPL_TEST(the_erased_scan_finds_a_definition_by_the_symbol_it_is_linked_as) {
    const ParseRequest request =
        request_for(std::string(positive) + std::string(other) + std::string(both), {"pick(int", "both("});
    const auto parsed = cppl::clangbridge::parse(request);
    CPPL_CHECK(parsed.has_value());
    const auto picks = named(*parsed, "pick");
    CPPL_CHECK_EQ(picks.size(), std::size_t{2});

    ParseRequest scan = request;
    scan.selection = {};
    for (const Function* pick : picks) {
        scan.abi_symbols = {{pick->usr, pick->linkage_name}};
        const auto erased = cppl::clangbridge::parse(scan);
        CPPL_CHECK(erased.has_value());
        CPPL_CHECK(!erased->has_errors);
        CPPL_CHECK_EQ(erased->functions.size(), std::size_t{1});
        CPPL_CHECK_EQ(erased->functions.front().usr, pick->usr);
        CPPL_CHECK_EQ(erased->functions.front().linkage_name, pick->linkage_name);
        CPPL_CHECK(erased->functions.front().abi_snapshot.has_value());
    }

    // Both, asked for in the other order: each definition is found once.
    scan.abi_symbols = {{picks[1]->usr, picks[1]->linkage_name}, {picks[0]->usr, picks[0]->linkage_name}};
    const auto each = cppl::clangbridge::parse(scan);
    CPPL_CHECK(each.has_value());
    CPPL_CHECK_EQ(each->functions.size(), std::size_t{2});
    CPPL_CHECK(each->functions[0].usr != each->functions[1].usr);
    for (const Function& found : each->functions) {
        const Function* meant = linked_as(picks, found.linkage_name);
        CPPL_CHECK(meant != nullptr);
        CPPL_CHECK_EQ(found.usr, meant->usr);
    }

    // The unit that verified the second overload alone named it by the USR.
    scan.abi_symbols = {{std::string(usr), std::string(other_symbol)}};
    const auto first_met = cppl::clangbridge::parse(scan);
    CPPL_CHECK(first_met.has_value());
    CPPL_CHECK_EQ(first_met->functions.size(), std::size_t{1});
    CPPL_CHECK_EQ(first_met->functions.front().linkage_name, std::string(other_symbol));

    // A name recorded with the symbol of another declaration means none.
    const Function* second = linked_as(picks, other_symbol);
    CPPL_CHECK(second != nullptr);
    scan.abi_symbols = {{second->usr, std::string(positive_symbol)}};
    const auto none = cppl::clangbridge::parse(scan);
    CPPL_CHECK(none.has_value());
    CPPL_CHECK(none->functions.empty());
    scan.abi_symbols = {{std::string(usr), "_Z4pickUa9enable_ifIXltfL0p_Li0EEEi"}};
    const auto unlinked = cppl::clangbridge::parse(scan);
    CPPL_CHECK(unlinked.has_value());
    CPPL_CHECK(unlinked->functions.empty());
}

// SPEC: TEMPLATE-001, TEMPLATE-003. Two local classes of one name in one
// function are printed alike, in the USR of a specialization and in its
// template arguments. Each specialization is named apart, and its arguments
// end with the name of the function whose body states its contract.
CPPL_TEST(specializations_for_two_local_classes_of_one_name_are_told_apart) {
    const auto parsed = cppl::clangbridge::parse(request_for(R"cpp(template <class T> int value(T) { return T::k; }
inline int use(bool which) {
    if (which) {
        struct S { enum { k = 1 }; };
        return value(S{});
    }
    struct S { enum { k = 2 }; };
    return value(S{});
}
int used() { return use(true) + use(false); }
)cpp",
                                                             {"value(T)"}));
    CPPL_CHECK(parsed.has_value());
    CPPL_CHECK(!parsed->has_errors);
    const auto values = named(*parsed, "value");
    CPPL_CHECK_EQ(values.size(), std::size_t{2});
    const Function* first = values[0]->usr.contains("@linked@") ? values[1] : values[0];
    const Function* second = first == values[0] ? values[1] : values[0];
    CPPL_CHECK(!first->usr.contains("@linked@"));
    // The second is named by the USR and the symbol Clang mangles it as, which
    // numbers the second class; neither is linked from another unit.
    CPPL_CHECK(second->usr.starts_with(first->usr + "@linked@_Z5value"));
    CPPL_CHECK(first->linkage_name.empty() && second->linkage_name.empty());
    CPPL_CHECK_EQ(first->primary_usr, second->primary_usr);
    CPPL_CHECK(!first->template_arguments.empty());
    CPPL_CHECK(!second->template_arguments.empty());
    CPPL_CHECK(first->template_arguments != second->template_arguments);
    CPPL_CHECK(first->template_arguments.back().kind == TemplateArgument::Kind::Enclosing);
    CPPL_CHECK_EQ(first->template_arguments.back().spelling, first->usr);
    CPPL_CHECK_EQ(second->template_arguments.back().spelling, second->usr);
}

// SPEC: TEMPLATE-003, DECLCOVER-015. Two function templates told apart by a
// requires-clause carry one USR and no symbol: a template is linked as none.
// The second is named by the USR and its place among those that carry it, so
// a specialization of each names the template it came from.
CPPL_TEST(two_templates_of_one_usr_are_named_by_their_place) {
    const auto parsed = cppl::clangbridge::parse(request_for(R"cpp(template <class T> int rank(T) { return 1; }
template <class T> requires (sizeof(T) == 4) int rank(T) { return 2; }
int ranks() { return rank('a') + rank(7); }
)cpp",
                                                             {"rank(T)"}));
    CPPL_CHECK(parsed.has_value());
    CPPL_CHECK(!parsed->has_errors);
    const auto ranks = named(*parsed, "rank");
    CPPL_CHECK_EQ(ranks.size(), std::size_t{2});
    const Function* first = ranks[0]->primary_usr.contains("@declared@") ? ranks[1] : ranks[0];
    const Function* second = first == ranks[0] ? ranks[1] : ranks[0];
    CPPL_CHECK(!first->primary_usr.empty());
    CPPL_CHECK(!first->primary_usr.contains("@declared@"));
    CPPL_CHECK_EQ(second->primary_usr, first->primary_usr + "@declared@2");
    CPPL_CHECK(first->usr != second->usr);
}
