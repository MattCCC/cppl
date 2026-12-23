// What the bridge takes for the operands of a construct libclang shows
// (SPEC.md EXPR-031).
//
// libclang lists the expressions that stand in a type, a qualifier or a
// template argument list beside the operands of the construct that writes them,
// and shows an expression it exposes no kind of like the nodes Clang adds
// around one. The bridge tells them apart by how each construct is written:
// where its operands stand, whether a node spans exactly what it holds, and
// which tokens it is written with. Each case names a construct by its text and
// kind and states what is read as its operands, so that a libclang which shows
// one of them otherwise fails here and not in a proof. Each case runs in
// C++17, C++20, C++23 and C++26, a comparison that is rewritten from C++20 on.
//
// SPEC: EXPR-024, EXPR-025, EXPR-031

#include "cppl/testing/test.hpp"
#include "places.hpp"
#include "resource_objects_support.hpp"

#include <clang-c/CXSourceLocation.h>
#include <clang-c/Index.h>
#include <optional>
#include <string>
#include <string_view>
#include <vector>

using namespace cppl;
using namespace resource_objects_test;

namespace {

namespace bridge = clangbridge::detail::bridge;

constexpr std::string_view kDeclarations = "template <int N, class T> using Pick = T;\n"
                                           "template <class T> T same(T v) { return v; }\n"
                                           "template <class T> struct Box { using type = T; };\n"
                                           "struct Made { int v; Made(int a, int b) : v(a + b) {} };\n"
                                           "struct Base { int b; };\n"
                                           "struct D : Base { int own; int get(D other); };\n";

std::string text_of(CXCursor cursor, std::string_view source) {
    const CXSourceRange extent = clang_getCursorExtent(cursor);
    unsigned begin = 0;
    unsigned end = 0;
    clang_getFileLocation(clang_getRangeStart(extent), nullptr, nullptr, nullptr, &begin);
    clang_getFileLocation(clang_getRangeEnd(extent), nullptr, nullptr, nullptr, &end);
    return begin < end && end <= source.size() ? std::string(source.substr(begin, end - begin)) : std::string();
}

// The outermost cursor of `kind` that is written `text`.
CXCursor construct(const Unit& unit, std::string_view source, CXCursorKind kind, std::string_view text) {
    struct Search {
        std::string_view source;
        CXCursorKind kind;
        std::string_view text;
        CXCursor found;
    } search{source, kind, text, clang_getNullCursor()};
    clang_visitChildren(
        clang_getTranslationUnitCursor(unit.translation_unit()),
        [](CXCursor cursor, CXCursor /*parent*/, CXClientData data) {
            auto* wanted = static_cast<Search*>(data);
            if (clang_getCursorKind(cursor) == wanted->kind && text_of(cursor, wanted->source) == wanted->text) {
                wanted->found = cursor;
                return CXChildVisit_Break;
            }
            return CXChildVisit_Recurse;
        },
        &search);
    if (clang_Cursor_isNull(search.found) != 0) {
        testing::fail(__FILE__, __LINE__, "no such construct is shown: " + std::string(text));
    }
    return search.found;
}

std::string listed(const std::vector<std::string>& texts) {
    std::string list;
    for (const std::string& text : texts) {
        list += "[" + text + "]";
    }
    return list;
}

struct Case {
    CXCursorKind kind;
    std::string_view text;
    std::vector<std::string> operands;
    std::string_view statement; // The body of `void subject(int x, int y, D other, int* p)`.
};

const std::vector<Case>& operand_cases() {
    static const std::vector<Case> cases{
        // A cast converts the expression after its type.
        {CXCursor_CXXStaticCastExpr, "static_cast<decltype(x)>(y)", {"y"}, "static_cast<decltype(x)>(y);"},
        {CXCursor_CXXStaticCastExpr, "static_cast<D&>(other)", {"other"}, "static_cast<D&>(other);"},
        {CXCursor_CXXConstCastExpr, "const_cast<decltype(x)&>(y)", {"y"}, "const_cast<decltype(x)&>(y);"},
        {CXCursor_CXXReinterpretCastExpr,
         "reinterpret_cast<decltype(x)&>(y)",
         {"y"},
         "reinterpret_cast<decltype(x)&>(y);"},
        {CXCursor_CStyleCastExpr, "(Pick<7, int>)y", {"y"}, "(Pick<7, int>)y;"},
        {CXCursor_CXXFunctionalCastExpr, "decltype(x)(y)", {"y"}, "return void(decltype(x)(y));"},
        {CXCursor_CXXFunctionalCastExpr, "Pick<sizeof(x), int>{y}", {"{y}"}, "Pick<sizeof(x), int>{y};"},
        // A type that evaluates an expression keeps it.
        {CXCursor_CStyleCastExpr, "(int(*)[x])p", {"x", "p"}, "(int(*)[x])p;"},
        // A name has no operand, whatever its template arguments hold.
        {CXCursor_DeclRefExpr, "same<decltype(x)>", {}, "same<decltype(x)>(y);"},
        // The arguments of a constructor follow the type it makes.
        {CXCursor_CallExpr, "Pick<sizeof(x), Made>(y, 2)", {"y", "2"}, "Pick<sizeof(x), Made>(y, 2);"},
        {CXCursor_CallExpr, "Made(y, x)", {"y", "x"}, "Made(y, x);"},
        // A declaration is initialized by its initializer alone.
        {CXCursor_VarDecl, "decltype(x) n", {}, "decltype(x) n;"},
        {CXCursor_VarDecl, "Pick<7, int> n", {}, "Pick<7, int> n;"},
        {CXCursor_VarDecl, "decltype(x) n = y", {"y"}, "decltype(x) n = y;"},
        {CXCursor_VarDecl, "Pick<7, int> n{y}", {"{y}"}, "Pick<7, int> n{y};"},
        {CXCursor_VarDecl, "int n = x + y", {"x + y"}, "int n = x + y;"},
        // A member is read from the object written before it, if one is.
        {CXCursor_MemberRefExpr, "other.b", {"other"}, "other.b;"},
        {CXCursor_MemberRefExpr, "other.D::b", {"other"}, "other.D::b;"},
        {CXCursor_MemberRefExpr, "other.decltype(other)::b", {"other"}, "other.decltype(other)::b;"},
    };
    return cases;
}

std::string unit_of(std::string_view statement) {
    return std::string(kDeclarations) + "void subject(int x, int y, D other, int* p) { " + std::string(statement) +
           " }\n";
}

} // namespace

CPPL_TEST(only_the_operands_of_a_construct_are_read_as_its_own) {
    for (const std::string_view standard : kStandards) {
        for (const Case& expected : operand_cases()) {
            const std::string source = unit_of(expected.statement);
            const Unit unit(source, standard);
            std::vector<std::string> operands;
            for (const CXCursor child : bridge::children_of(construct(unit, source, expected.kind, expected.text))) {
                if (clang_isExpression(clang_getCursorKind(child)) != 0) {
                    operands.push_back(text_of(child, source));
                }
            }
            if (operands != expected.operands) {
                testing::fail(__FILE__, __LINE__,
                              "in " + std::string(standard) + " '" + std::string(expected.text) +
                                  "' has the operands " + listed(operands) + " and not " + listed(expected.operands));
            }
        }
    }
}

// Within a member function a member named with a qualifier alone is one of the
// implicit object, which libclang does not show.
CPPL_TEST(a_qualified_member_of_the_implicit_object_has_no_operand) {
    for (const std::string_view standard : kStandards) {
        const std::string source =
            std::string(kDeclarations) + "int D::get(D other) { return decltype(other)::own; }\n";
        const Unit unit(source, standard);
        const CXCursor member = construct(unit, source, CXCursor_MemberRefExpr, "decltype(other)::own");
        CPPL_CHECK(bridge::children_of(member).empty());
        CPPL_CHECK(!bridge::written_children_of(member).empty());
    }
}

// A cast's operand is the last expression it shows, and an implicit node has
// the operand it spans exactly. A construct that is written has none, though
// libclang shows it as the same kind of node.
CPPL_TEST(an_implicit_node_has_exactly_the_extent_of_its_operand) {
    for (const std::string_view standard : kStandards) {
        const std::string source = unit_of("long n = y; long m = static_cast<decltype(x)>(y); bool b = "
                                           "__is_integral(decltype(x)); (void)(x ?: y);");
        const Unit unit(source, standard);
        const std::optional<CXCursor> converted =
            bridge::implicit_operand(construct(unit, source, CXCursor_UnexposedExpr, "y"));
        CPPL_CHECK(converted.has_value());
        const std::optional<CXCursor> cast =
            bridge::cast_operand(construct(unit, source, CXCursor_CXXStaticCastExpr, "static_cast<decltype(x)>(y)"));
        CPPL_CHECK(cast.has_value());
        if (cast.has_value()) {
            CPPL_CHECK_EQ(text_of(*cast, source), std::string("y"));
        }
        for (const std::string_view written : {"__is_integral(decltype(x))", "x ?: y"}) {
            const CXCursor shown = construct(unit, source, CXCursor_UnexposedExpr, written);
            CPPL_CHECK(!bridge::implicit_operand(shown).has_value());
            CPPL_CHECK(!bridge::enclosed_operand(shown).has_value());
            CPPL_CHECK(!bridge::value_initialization(shown));
            CPPL_CHECK(clang_equalCursors(bridge::strip_parens(shown), shown) != 0);
        }
    }
}

// A comparison C++20 rewrites is the one node whose operand has another extent:
// the node spans the operator as it is written, and holds what it is rewritten
// to, the negation of `==` or the call with its operands exchanged. A negation
// written in its place is no such form.
CPPL_TEST(a_comparison_that_is_rewritten_is_seen_through) {
    for (const std::string_view standard : kStandards) {
        if (standard == "c++17") {
            continue;
        }
        const std::string source = "struct Same { int v; bool operator==(const Same& o) const { return v == o.v; } };\n"
                                   "struct Count { int v; bool operator==(int o) const { return v == o; } };\n"
                                   "bool subject(Same a, Same b, Count c) { return a != b || 3 == c || !(a == b); }\n";
        const Unit unit(source, standard);
        const std::optional<CXCursor> negated =
            bridge::implicit_operand(construct(unit, source, CXCursor_UnexposedExpr, "a != b"));
        CPPL_CHECK(negated.has_value());
        if (negated.has_value()) {
            CPPL_CHECK_EQ(clang_getCursorKind(*negated), CXCursor_UnaryOperator);
        }
        const std::optional<CXCursor> exchanged =
            bridge::implicit_operand(construct(unit, source, CXCursor_UnexposedExpr, "3 == c"));
        CPPL_CHECK(exchanged.has_value());
        if (exchanged.has_value()) {
            CPPL_CHECK_EQ(clang_getCursorKind(*exchanged), CXCursor_CallExpr);
        }
        const CXCursor written = construct(unit, source, CXCursor_UnaryOperator, "!(a == b)");
        CPPL_CHECK(!bridge::implicit_operand(written).has_value());
    }
}

// `T()` of a scalar type is its zero, however `T` is written; a call of a
// builtin written alike is not.
CPPL_TEST(only_empty_parentheses_after_a_type_are_its_zero) {
    for (const std::string_view standard : kStandards) {
        for (const std::string_view zero :
             {"int()", "unsigned()", "decltype(x)()", "Pick<7, int>()", "Pick<sizeof(x), int>()", "Box<int>::type()",
              "typename Box<Box<int>>::type::type()", "::Pick<7, int>()", "decltype(same<int>(x))()"}) {
            const std::string source = unit_of("auto n = " + std::string(zero) + ";");
            const Unit unit(source, standard);
            const CXCursor shown = construct(unit, source, CXCursor_UnexposedExpr, zero);
            if (!bridge::value_initialization(shown) || bridge::implicit_operand(shown).has_value()) {
                testing::fail(__FILE__, __LINE__,
                              "in " + std::string(standard) + " '" + std::string(zero) + "' is not read as a zero");
            }
        }
        const std::string source = unit_of("auto n = __builtin_LINE();");
        const Unit unit(source, standard);
        CPPL_CHECK(!bridge::value_initialization(construct(unit, source, CXCursor_UnexposedExpr, "__builtin_LINE()")));
    }
}
