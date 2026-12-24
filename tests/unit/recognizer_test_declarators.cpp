// Recognizer tests (unit_recognizer_test): the names, parameters and scopes read
// past what brackets hold, explicit instantiations, and lists whose commas
// belong to template arguments.

#include "cppl/diagnostics/diagnostic.hpp"
#include "cppl/frontend/syntax.hpp"
#include "cppl/frontend/token.hpp"
#include "cppl/testing/test.hpp"
#include "recognizer_test_support.hpp"

#include <cstddef>
#include <string>
#include <vector>

using namespace recognizer_test_detail;

namespace {

// A declaration under test, and what is recorded of it.
struct Declared {
    std::string text;
    std::string return_type;
    std::string name;
    std::string parameters = "int x";
};

void check_declared(const Declared& expected) {
    const std::string text = expected.text + " ensures (result == x) { return x; }\n";
    const cppl::frontend::TokenStream stream = cppl::frontend::lex(text, "main.cpp");
    cppl::diagnostics::Engine engine;
    const cppl::frontend::Syntax syntax = cppl::frontend::recognize(stream, engine);
    CPPL_CHECK(!engine.has_errors());
    CPPL_CHECK_EQ(syntax.verified_functions.size(), std::size_t{1});
    if (syntax.verified_functions.size() != 1) {
        return;
    }
    const cppl::frontend::VerifiedFunction& function = syntax.verified_functions[0];
    CPPL_CHECK_EQ(std::string(stream.spelling(function.return_type)), expected.return_type);
    CPPL_CHECK_EQ(function.function_name, expected.name);
    CPPL_CHECK_EQ(std::string(stream.spelling(function.parameters)), expected.parameters);
}

using Spelled = std::vector<std::string>;

// The components of `measure`, stated on the one loop of a function.
Spelled components_of(const std::string& measure) {
    const std::string text = "verified unsigned f(unsigned n) ensures (result == n) { unsigned i = 0u;\n"
                             "  while (i < n) invariant (i <= n) decreases (" +
                             measure + ") { ++i; } return i; }\n";
    const cppl::frontend::TokenStream stream = cppl::frontend::lex(text, "main.cpp");
    cppl::diagnostics::Engine engine;
    const cppl::frontend::Syntax syntax = cppl::frontend::recognize(stream, engine);
    Spelled components;
    if (engine.has_errors() || syntax.loops.size() != 1) {
        return components;
    }
    if (const auto& stated = syntax.loops[0].decreases; stated.has_value()) {
        for (const auto& component : cppl::frontend::measure_components(stream, *stated)) {
            components.emplace_back(stream.spelling(component.expression));
        }
    }
    return components;
}

// The terms `exact a(<arguments>);` instantiates `a` at.
Spelled proof_arguments_of(const std::string& arguments) {
    const std::string text = "proof b(unsigned x)\n    proves (second(x))\n{\n    exact a(" + arguments + ");\n}\n";
    Recognized result;
    recognize(text, result);
    Spelled terms;
    if (result.engine.has_errors() || result.syntax.proofs.size() != 1) {
        return terms;
    }
    for (const auto& argument : result.syntax.proofs[0].statements[0].arguments) {
        terms.push_back(text.substr(argument.span.offset, argument.span.length));
    }
    return terms;
}

std::string first_message(const std::string& text) {
    Recognized result;
    recognize(text, result);
    return result.engine.diagnostics().empty() ? std::string{} : result.engine.diagnostics().front().message;
}

} // namespace

// SPEC: WORD-015, TEMPLATE-001
// What template arguments, `decltype` and attributes hold in parentheses or
// braces is never the declarator: the name and the parameters are those that
// stand outside them.
CPPL_TEST(a_declarator_is_read_past_what_brackets_hold) {
    for (const Declared& declared : std::vector<Declared>{
             {"verified Is<(2)>::type f(int x)", "Is<(2)>::type ", "f"},
             {"verified Is<two()>::type f(int x)", "Is<two()>::type ", "f"},
             {"verified Is<int{2}>::type f(int x)", "Is<int{2}>::type ", "f"},
             {"verified Is<static_cast<int>(2)>::type f(int x)", "Is<static_cast<int>(2)>::type ", "f"},
             {"verified Is<Is<sizeof(int)>::value>::type f(int x)", "Is<Is<sizeof(int)>::value>::type ", "f"},
             {"verified If<(sizeof(int) > 2), int, long> f(int x)", "If<(sizeof(int) > 2), int, long> ", "f"},
             {"verified decltype(two()) f(int x)", "decltype(two()) ", "f"},
             {"template <> verified int f<(2)>(int x)", "int ", "f"},
             {"template <> verified int f<int{2}>(int x)", "int ", "f"},
             {"template <> verified int f<static_cast<int>(2), sizeof(int)>(int x)", "int ", "f"},
             {"template <> verified Is<(2)>::type f<(3 > 2)>(int x)", "Is<(2)>::type ", "f"},
             {"verified int f [[nodiscard(\"(\")]] (int x)", "int ", "f"},
             {"verified int f __attribute__((noinline)) (int x)", "int ", "f"},
         }) {
        check_declared(declared);
    }
}

// SPEC: WORD-015
// Parentheses around a name alone, which a parameter list follows, enclose the
// declarator-id. Its return type ends before them, also where that type is a
// name, as in `T (f)(int x)`: no function returns a function.
CPPL_TEST(a_parenthesized_declarator_id_is_the_name) {
    for (const Declared& declared : std::vector<Declared>{
             {"verified int (f)(int x)", "int ", "f"},
             {"verified int ((f))(int x)", "int ", "f"},
             {"verified Number (f)(int x)", "Number ", "f"},
             {"verified ns::Number<int> (f)(int x)", "ns::Number<int> ", "f"},
             {"template <> verified int (f<(2)>)(int x)", "int ", "f"},
             {"verified int (f [[nodiscard]])(int x)", "int ", "f"},
         }) {
        check_declared(declared);
    }
}

// SPEC: CLASS-004, WORD-017
// The condition of `explicit (c)` is no parameter list, before or after the
// modifiers.
CPPL_TEST(a_conditionally_explicit_constructor_is_read_past_its_condition) {
    for (const char* specifiers : {"explicit (sizeof(int) == 4) verified", "verified explicit (sizeof(int) == 4)",
                                   "explicit (two()) constexpr verified"}) {
        const std::string text = std::string("struct A {\n    int x;\n    ") + specifiers +
                                 " A(int v) ensures (this->x == v) : x(v) {}\n};\n";
        const cppl::frontend::TokenStream stream = cppl::frontend::lex(text, "main.cpp");
        cppl::diagnostics::Engine engine;
        const cppl::frontend::Syntax syntax = cppl::frontend::recognize(stream, engine);
        CPPL_CHECK(!engine.has_errors());
        CPPL_CHECK_EQ(syntax.verified_functions.size(), std::size_t{1});
        if (syntax.verified_functions.size() == 1) {
            CPPL_CHECK(syntax.verified_functions[0].constructor);
            CPPL_CHECK_EQ(syntax.verified_functions[0].function_name, std::string("A"));
            CPPL_CHECK_EQ(std::string(stream.spelling(syntax.verified_functions[0].parameters)), std::string("int v"));
        }
    }
}

// SPEC: LAW-005, WORD-008
// A class or a namespace is a scope whatever its attributes, its alignment and
// the template arguments of its bases hold in parentheses or braces, so the
// declarations in it are read. The parameters of a function are no part of such
// a head, and its body no scope a Law is declared in.
CPPL_TEST(a_scope_is_read_past_what_its_head_holds) {
    for (const char* head : {
             "namespace [[deprecated(\"old\")]] n",
             "namespace __attribute__((visibility(\"default\"))) n",
             "inline namespace [[deprecated(\"old\")]] n",
             "struct alignas(8) S",
             "struct __attribute__((aligned(8))) S",
             "struct [[nodiscard(\"use\")]] alignas(sizeof(int)) S",
             "struct __declspec(align(8)) S final",
             "struct S : Base<(3 + 2)>",
             "struct S : std::integral_constant<unsigned long, sizeof(int)>",
             "struct S : decltype(base)",
             "struct S : First<int{2}>, private Second<two()>",
             "template <> struct S<(2)>",
         }) {
        Recognized result;
        recognize(std::string(head) + " { law l(int x) proves (x == x); };\n", result);
        CPPL_CHECK(!result.engine.has_errors());
        CPPL_CHECK_EQ(result.syntax.laws.size(), std::size_t{1});
    }
    for (const char* head : {
             "struct S f(int x)",
             "struct S f(int x) noexcept(sizeof(int) == 4)",
             "struct S f [[nodiscard(\"use\")]] (int x)",
             "auto f(int x) -> decltype(S{x})",
         }) {
        CPPL_CHECK_EQ(first_message(std::string(head) + " { law l(int y) proves (y == y); return S{x}; }\n"),
                      std::string("law 'l' is declared outside namespace scope and class scope"));
    }
}

// SPEC: TEMPLATE-001, STDMODEL-020
// An explicit instantiation is recorded with what a reference to it states: its
// name as written, whether that name states template arguments, and the declared
// type around an unqualified one.
CPPL_TEST(an_explicit_instantiation_is_recorded_with_its_declared_type) {
    struct Expected {
        std::string text;
        std::string id_expression;
        bool states_arguments;
        std::string before;
        std::string after;
    };
    for (const Expected& expected : std::vector<Expected>{
             {"template int same(int);", "same", false, "int ", "( int ) "},
             {"template int same<>(int);", "same<>", false, "int ", "( int ) "},
             {"template int same<int>(int);", "same<int>", true, "int ", "( int ) "},
             {"template int (same<int>)(int);", "same<int>", true, "int ( ", ") ( int ) "},
             {"template int same<(2), two()>(int);", "same<(2), two()>", true, "int ", "( int ) "},
             {"template Is<(2)>::type same<int>(int) noexcept;", "same<int>", true, "Is < ( 2 ) > :: type ",
              "( int ) noexcept "},
             {"template __attribute__((used)) int same<int>(int);", "same<int>", true, "int ", "( int ) "},
             {"template S same<S>(S);", "same<S>", true, "S ", "( S ) "},
             {"template n::S n::same<n::S>(S);", "n::same<n::S>", true, "", ""},
             {"template int ::n::same<int>(int);", "::n::same<int>", true, "", ""},
             {"template int (::n::same<int>)(int);", "::n::same<int>", true, "", ""},
             {"template int (n::Box<(2)>::same<int>)(int);", "n::Box<(2)>::same<int>", true, "", ""},
             {"template int n::Box<2>::template same<int>(int);", "n::Box<2>::template same<int>", true, "", ""},
             {"template int n::Box<(2)>::same(int);", "n::Box<(2)>::same", false, "", ""},
         }) {
        const std::string text = expected.text + "\n";
        const cppl::frontend::TokenStream stream = cppl::frontend::lex(text, "main.cpp");
        cppl::diagnostics::Engine engine;
        const cppl::frontend::Syntax syntax = cppl::frontend::recognize(stream, engine);
        CPPL_CHECK(!engine.has_errors());
        CPPL_CHECK_EQ(syntax.explicit_instantiations.size(), std::size_t{1});
        if (syntax.explicit_instantiations.size() != 1) {
            continue;
        }
        const cppl::frontend::ExplicitInstantiation& found = syntax.explicit_instantiations[0];
        CPPL_CHECK_EQ(found.function_name, std::string("same"));
        CPPL_CHECK_EQ(std::string(stream.spelling(found.id_expression)), expected.id_expression);
        CPPL_CHECK_EQ(found.states_arguments, expected.states_arguments);
        CPPL_CHECK_EQ(found.before_name, expected.before);
        CPPL_CHECK_EQ(found.after_name, expected.after);
    }
    for (const char* text : {"extern template int same<int>(int);\n", "template struct Box<int>;\n",
                             "template struct Box<two()>;\n", "template int limit<int>;\n"}) {
        Recognized result;
        recognize(text, result);
        CPPL_CHECK(!result.engine.has_errors());
        CPPL_CHECK(result.syntax.explicit_instantiations.empty());
    }
}

// SPEC: TERMINATION-004
// The commas of template arguments separate no components of a measure. No
// comparison is a measure, so `a < b, c > (d)` is the call it reads as in C++;
// two conditions stay two components.
CPPL_TEST(the_commas_of_template_arguments_separate_no_measures) {
    CPPL_CHECK(components_of("limit<unsigned, 9u>::value - i") == (Spelled{"limit<unsigned, 9u>::value - i"}));
    CPPL_CHECK(components_of("pick<int, 3>(n), i") == (Spelled{"pick<int, 3>(n)", "i"}));
    CPPL_CHECK(components_of("static_cast<If<true, unsigned, int>>(n)") ==
               (Spelled{"static_cast<If<true, unsigned, int>>(n)"}));
    CPPL_CHECK(components_of("pick<a, b>(n)") == (Spelled{"pick<a, b>(n)"}));
    CPPL_CHECK(components_of("kLimit<a, b>") == (Spelled{"kLimit<a, b>"}));
    CPPL_CHECK(components_of("i < j ? i : j, i > j ? i : j") == (Spelled{"i < j ? i : j", "i > j ? i : j"}));
    CPPL_CHECK(components_of("i < j ? 1 : 2, n > (i)") == (Spelled{"i < j ? 1 : 2", "n > (i)"}));
    CPPL_CHECK(components_of("b ? i : j < n, i > (j)") == (Spelled{"b ? i : j < n", "i > (j)"}));
    CPPL_CHECK(components_of("(i < j), (i > j)") == (Spelled{"(i < j)", "(i > j)"}));
    CPPL_CHECK(components_of("n - i, std::array<int, 2>{}.size()") ==
               (Spelled{"n - i", "std::array<int, 2>{}.size()"}));
}

// SPEC: PROOFSRC-005
// So it is among the terms a proof reference is instantiated at, where a list
// can only be one of template arguments. A term may be a comparison, so what
// also reads as two of them stays two.
CPPL_TEST(the_commas_of_template_arguments_separate_no_proof_arguments) {
    CPPL_CHECK(proof_arguments_of("static_cast<If<true, unsigned, int>>(x), 1u") ==
               (Spelled{"static_cast<If<true, unsigned, int>>(x)", "1u"}));
    CPPL_CHECK(proof_arguments_of("limit<unsigned, 9u>::value, x") == (Spelled{"limit<unsigned, 9u>::value", "x"}));
    CPPL_CHECK(proof_arguments_of("static_cast<Pair<A, B>>(x), 1u") == (Spelled{"static_cast<Pair<A, B>>(x)", "1u"}));
    CPPL_CHECK(proof_arguments_of("pick<int, 3>(x)") == (Spelled{"pick<int, 3>(x)"}));
    CPPL_CHECK(proof_arguments_of("a < b, c > d") == (Spelled{"a < b", "c > d"}));
    CPPL_CHECK(proof_arguments_of("a < b, c > (d)") == (Spelled{"a < b", "c > (d)"}));
    CPPL_CHECK(proof_arguments_of("a < int(b), c > (d)") == (Spelled{"a < int(b)", "c > (d)"}));
}

// SPEC: CONTRACT-003, CONTRACT-024, TERMINATION-004
// A clause that is written twice, or that its declaration has no place for, is
// refused at that clause, with what to write in its stead.
CPPL_TEST(a_clause_too_many_is_refused_where_it_stands) {
    struct Refused {
        std::string before;
        std::string from; // the clause and what follows it
        std::string message;
    };
    for (const Refused& refused : std::vector<Refused>{
             {"proof p(int x) proves (x == x) ", "proves (x == x) { refl; }",
              "use one 'proves' clause; combine conjoined predicates with '&&' (SPEC.md CONTRACT-003, CONTRACT-024)"},
             {"proof p(int x) proves (x == x) ", "decreases (x) { refl; }",
              "a proof declaration has no 'decreases' clause"},
             {"proof p(int x) ", "invariant (x > 0) proves (x == x) { refl; }",
              "a proof declaration has no 'invariant' clause"},
             {"law l(int x) ", "invariant (x > 0) proves (x == x);", "a Law has only 'expects' and 'proves' clauses"},
             {"verified unsigned f(unsigned n) ensures (result == n) decreases (n) ", "decreases (n) { return n; }",
              "use one 'decreases' clause; list the components of a lexicographic measure in it, as in 'decreases "
              "(outer, inner)' (SPEC.md CONTRACT-003, TERMINATION-004)"},
         }) {
        Recognized result;
        recognize(refused.before + refused.from + "\n", result);
        CPPL_CHECK_EQ(result.engine.diagnostics().size(), std::size_t{1});
        if (result.engine.diagnostics().size() == 1) {
            CPPL_CHECK_EQ(result.engine.diagnostics()[0].message, refused.message);
            CPPL_CHECK_EQ(std::size_t{result.engine.diagnostics()[0].location.column}, refused.before.size() + 1);
        }
    }
}

// SPEC: LOOP-001, WORD-008
// `invariant (x) {i};` declares `x` of a type named `invariant` in a loop's
// body; `invariant (true) {}` is a clause and the body, since no declaration
// names a keyword.
CPPL_TEST(a_keyword_in_the_parentheses_of_a_loop_clause_is_no_declared_name) {
    for (const char* stated : {"true", "false", "nullptr", "this"}) {
        Recognized clause;
        recognize(std::string("verified void f(unsigned n) expects (true) { while (n > 0u) invariant (") + stated +
                      ") {} ; }\n",
                  clause);
        CPPL_CHECK(!clause.engine.has_errors());
        CPPL_CHECK_EQ(clause.syntax.loops.size(), std::size_t{1});
    }
    Recognized declared;
    recognize("int f(int i) { while (i > 0) invariant (x) {i}; return i; }\n", declared);
    CPPL_CHECK(!declared.engine.has_errors());
    CPPL_CHECK(declared.syntax.loops.empty());
}
