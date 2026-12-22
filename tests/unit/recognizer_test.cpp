// Contextual recognition: a C++L word is only C++L syntax where ordinary C++
// cannot mean it (SPEC.md 3.1, GRAMMAR.md 1).

#include "cppl/diagnostics/diagnostic.hpp"
#include "cppl/frontend/syntax.hpp"
#include "cppl/frontend/token.hpp"
#include "cppl/frontend/words.hpp"
#include "cppl/source/location.hpp"
#include "cppl/testing/test.hpp"
#include "recognizer_test_support.hpp"

#include <cstddef>
#include <cstdint>
#include <string>
#include <string_view>
#include <utility>
#include <vector>

using namespace recognizer_test_detail;

CPPL_TEST(a_law_declaration_is_recognized) {
    Recognized result;
    recognize("law identity_returns_input(int x)\n    proves (identity(x) == x);\n", result);

    CPPL_CHECK(!result.engine.has_errors());
    CPPL_CHECK_EQ(result.syntax.laws.size(), std::size_t{1});
    CPPL_CHECK_EQ(result.syntax.laws[0].name, std::string("identity_returns_input"));
    CPPL_CHECK_EQ(result.syntax.laws[0].clauses.size(), std::size_t{1});
    CPPL_CHECK(result.syntax.laws[0].proposition() != nullptr);
}

// SPEC: CXX-001, WORD-008, WORD-015, TEMPLATE-002, MODULE-001.
CPPL_TEST(concepts_on_placeholders_remain_constraints_in_mixed_units) {
    for (const char* declarations : {"template<class T> concept verified = true;\n"
                                     "template<class T> concept pure = true;\n",
                                     "import vocabulary;\n"}) {
        Recognized result;
        const std::string source = std::string(declarations) +
                                   "verified auto a = 1u;\n"
                                   "pure auto b = 2u;\n"
                                   "verified auto f(verified auto x) { return x; }\n"
                                   "pure decltype(auto) g() { return 1u; }\n"
                                   "verified auto checked(unsigned x) ensures (result == x) { return x; }\n"
                                   "verified auto stored(unsigned x) -> Index<8u> { return 0u; }\n"
                                   "pure unsigned twice(unsigned x) { return x + x; }\n";
        recognize(source, result);
        CPPL_CHECK(!result.engine.has_errors());
        CPPL_CHECK_EQ(result.syntax.pure_markers.size(), std::size_t{1});
        CPPL_CHECK_EQ(result.syntax.verified_functions.size(), std::size_t{2});
    }
}
CPPL_TEST(a_plain_auto_result_without_a_concept_still_marks_the_declaration) {
    Recognized result;
    recognize("pure auto f(unsigned x) { return x; }\n"
              "verified auto g(unsigned x) { return x; }\n",
              result);
    CPPL_CHECK_EQ(result.syntax.pure_markers.size(), std::size_t{1});
    CPPL_CHECK_EQ(result.syntax.verified_functions.size(), std::size_t{1});
}

CPPL_TEST(ordinary_identifiers_named_after_cppl_words_stay_ordinary) {
    Recognized result;
    recognize("int law = 1;\n"
              "void proof() {}\n"
              "struct ghost {};\n"
              "int verified = 0;\n"
              "int pure = 2;\n"
              "law_type trusted;\n",
              result);

    CPPL_CHECK(!result.engine.has_errors());
    CPPL_CHECK(result.syntax.empty());
}

CPPL_TEST(a_function_returning_a_type_named_law_is_not_a_law) {
    Recognized result;
    recognize("law make_law(int x);\nlaw other(int x) { return x; }\n", result);

    CPPL_CHECK(!result.engine.has_errors());
    CPPL_CHECK(result.syntax.empty());
}

CPPL_TEST(a_declaration_of_a_variable_whose_type_is_named_pure_stays_ordinary) {
    Recognized result;
    recognize("pure value;\npure f(int x);\n", result);

    CPPL_CHECK(!result.engine.has_errors());
    CPPL_CHECK(result.syntax.empty());
}

// SPEC: WORD-008, WORD-014
// A word followed by `::` is the first component of a nested-name-specifier.
// Read as a specifier, `pure::inner g()` would become a pure `::inner g()`: the
// same tokens with another return type, and no diagnostic.
CPPL_TEST(a_cppl_word_followed_by_a_scope_operator_is_a_qualified_name) {
    for (const char* text : {
             "pure::inner g() { return {}; }\n",
             "pure ::inner g() { return {}; }\n",
             "static pure::inner g() { return {}; }\n",
             "inline pure::inner g() { return {}; }\n",
             "constexpr pure::inner g() { return {}; }\n",
             "template <class T> pure::inner g(T) { return {}; }\n",
             "struct S { static pure::inner g() { return {}; } pure::inner h() const { return {}; } };\n",
             "pure::inner* g();\n",
             "pure::inner value;\n",
             "verified::inner g() { return {}; }\n",
             "verified :: inner g() { return {}; }\n",
             "static verified::R g(unsigned x) { return x; }\n",
             "unsafe::inner g() { return {}; }\n",
             "ghost::inner value;\n",
             "void f() { pure::f(); int a = pure::f(); static pure::inner kept; (void)a; }\n",
             "void f() { ghost::inner g; ghost::inner h = g; unsafe::inner u; verified::inner v; }\n",
             "void f() { cases::inner c{}; decompose::inner d{}; contradiction::inner e; }\n",
             "verified Factory::make() { return {}; }\n",
             "pure Factory::make() { return {}; }\n",
             "verified ns::value;\n",
             "verified unsigned f(unsigned x) ensures (result == x) { cases::inner c{}; ghost::inner g; return x; }\n",
         }) {
        Recognized result;
        recognize(text, result);
        CPPL_CHECK(result.engine.diagnostics().empty());
        CPPL_CHECK(result.syntax.pure_markers.empty());
        CPPL_CHECK(result.syntax.unsafe_functions.empty());
        CPPL_CHECK(result.syntax.ghost_declarations.empty());
        CPPL_CHECK(result.syntax.path_splits.empty());
        CPPL_CHECK(result.syntax.verified_functions.size() <= 1);
    }
}

// SPEC: WORD-014
// After the specifiers, a qualified return type may begin with a word: here
// `pure::inner` is the type, and only `verified` is a specifier.
CPPL_TEST(a_return_type_qualified_by_a_cppl_word_follows_the_specifiers) {
    Recognized result;
    const std::string text = "verified pure::inner f(int x) ensures (result.v == x) { return {x}; }\n"
                             "verified pure unsigned g(unsigned x) ensures (result == x) { return x; }\n";
    recognize(text, result);
    CPPL_CHECK(!result.engine.has_errors());
    CPPL_CHECK_EQ(result.syntax.verified_functions.size(), std::size_t{2});
    const auto& qualified = result.syntax.verified_functions[0];
    CPPL_CHECK_EQ(qualified.function_name, std::string("f"));
    CPPL_CHECK_EQ(text.substr(qualified.return_type.offset, qualified.return_type.length), std::string("pure::inner "));
    CPPL_CHECK_EQ(result.syntax.pure_markers.size(), std::size_t{1});
    CPPL_CHECK_EQ(result.syntax.pure_markers[0].function_name, std::string("g"));
}

// SPEC: WORD-008, WORD-015
// A word naming a type may be followed by the decl-specifiers C++ admits after
// a type name, an operator-function-id, a template-id declarator or an
// operator's alternative spelling. None of those states a return type after the
// word, so none is a C++L declaration.
CPPL_TEST(a_cppl_word_before_specifiers_or_an_operator_is_the_type_it_names) {
    for (const char* text : {
             "verified const c{};\n",
             "pure const c{};\n",
             "verified volatile c{};\n",
             "verified first __attribute__((used)) = 1;\n",
             "verified const n __attribute__((aligned(8))) __attribute__((used)) = 1;\n",
             "pure S::member __attribute((used));\n",
             "pure exported asm(\"kept\");\n",
             "pure exported __asm(\"kept\");\n",
             "verified exported __asm__(\"kept\");\n",
             "using ghost = int; extern \"C\" ghost count;\n",
             "using ghost = int; [[maybe_unused]] ghost local = 1;\n",
             "verified static s;\n",
             "verified constexpr c{};\n",
             "verified typedef alias;\n",
             "verified extern e;\n",
             "verified thread_local t;\n",
             "pure static make();\n",
             "verified inline make() { return {}; }\n",
             "verified constexpr make() { return {}; }\n",
             "unsafe const u{};\n",
             "struct S { verified mutable m; verified virtual get() const; verified static shared; };\n",
             "template <> verified pick<int>(int) { return {}; }\n",
             "verified operator*(verified a, verified b) { return a; }\n",
             "verified operator&(verified a, verified b) { return a; }\n",
             "verified S::operator*(verified b) { return b; }\n",
             "void f() { verified const local{}; verified static kept; pure and_eq mask; unsafe or_eq mask; }\n",
         }) {
        Recognized result;
        recognize(text, result);
        CPPL_CHECK(result.engine.diagnostics().empty());
        CPPL_CHECK(result.syntax.empty());
    }
}

// SPEC: CLASS-008
// An operator function's parameter list opens after its operator: the `()` of
// `operator()` and the `[]` of `operator[]` are its name, never its parameter
// list, so the declarations its contract is read from take its parameters. An
// operator function no C++L marks stays ordinary C++.
CPPL_TEST(an_operator_function_is_verified_over_its_own_parameters) {
    const std::string text = "struct A {\n"
                             "    verified unsigned operator()(unsigned k) const ensures (result == k) { return k; }\n"
                             "    verified unsigned operator[](unsigned i) const ensures (result == i) { return i; }\n"
                             "};\n"
                             "verified unsigned operator+(A a, unsigned b) ensures (result == b) { return b; }\n";
    const cppl::frontend::TokenStream stream = cppl::frontend::lex(text, "main.cpp");
    cppl::diagnostics::Engine engine;
    const cppl::frontend::Syntax syntax = cppl::frontend::recognize(stream, engine);
    CPPL_CHECK(!engine.has_errors());
    CPPL_CHECK_EQ(syntax.verified_functions.size(), std::size_t{3});
    const std::vector<std::pair<std::string, std::string>> expected = {
        {"operator()", "unsigned k"}, {"operator[]", "unsigned i"}, {"operator+", "A a, unsigned b"}};
    for (std::size_t index = 0; index < expected.size() && index < syntax.verified_functions.size(); ++index) {
        const cppl::frontend::VerifiedFunction& verified = syntax.verified_functions[index];
        CPPL_CHECK_EQ(verified.function_name, expected[index].first);
        CPPL_CHECK_EQ(std::string(stream.spelling(verified.parameters)), expected[index].second);
    }

    Recognized ordinary;
    recognize("struct B {\n"
              "    bool operator==(const B&) const = default;\n"
              "    unsigned operator()(unsigned k) const { return k; }\n"
              "    unsigned operator[](unsigned i) const { return i; }\n"
              "};\n",
              ordinary);
    CPPL_CHECK(ordinary.engine.diagnostics().empty());
    CPPL_CHECK(ordinary.syntax.empty());
}

// SPEC: WORD-015
// After those specifiers, a return type still makes the word a specifier: what
// follows the specifiers decides, as it does without them.
CPPL_TEST(a_return_type_after_ordinary_specifiers_still_follows_a_cppl_specifier) {
    Recognized result;
    recognize("verified inline unsigned f(unsigned x) ensures (result == x) { return x; }\n"
              "verified const unsigned g(unsigned x) ensures (result == x) { return x; }\n"
              "verified static unsigned h(unsigned x) ensures (result == x) { return x; }\n",
              result);
    CPPL_CHECK(!result.engine.has_errors());
    CPPL_CHECK_EQ(result.syntax.verified_functions.size(), std::size_t{3});
}

// SPEC: WORD-015
// Those specifiers belong to the declaration, wherever C++ lets them stand
// among the return type: each is recorded apart from the type, which `result`
// has without them, while `const` stays the type's own.
CPPL_TEST(ordinary_specifiers_after_a_cppl_specifier_are_the_declarations_not_the_return_types) {
    const std::string text = "struct S {\n"
                             "    verified static unsigned f(unsigned x) ensures (result == x) { return x; }\n"
                             "    verified unsigned static g(unsigned x) ensures (result == x) { return x; }\n"
                             "    verified const static unsigned h(unsigned x) ensures (result == x) { return x; }\n"
                             "    verified pure static unsigned k(unsigned x) ensures (result == x) { return x; }\n"
                             "};\n"
                             "verified inline constexpr unsigned m(unsigned x) ensures (result == x) { return x; }\n";
    const cppl::frontend::TokenStream stream = cppl::frontend::lex(text, "main.cpp");
    cppl::diagnostics::Engine engine;
    const cppl::frontend::Syntax syntax = cppl::frontend::recognize(stream, engine);
    CPPL_CHECK(!engine.has_errors());
    CPPL_CHECK_EQ(syntax.verified_functions.size(), std::size_t{5});
    const std::vector<std::pair<std::string, std::vector<std::string>>> expected = {
        {"static unsigned ", {"static"}},
        {"unsigned static ", {"static"}},
        {"const static unsigned ", {"static"}},
        {"static unsigned ", {"static"}},
        {"inline constexpr unsigned ", {"inline", "constexpr"}}};
    for (std::size_t index = 0; index < expected.size() && index < syntax.verified_functions.size(); ++index) {
        const cppl::frontend::VerifiedFunction& verified = syntax.verified_functions[index];
        CPPL_CHECK_EQ(std::string(stream.spelling(verified.return_type)), expected[index].first);
        CPPL_CHECK_EQ(verified.declaration_specifiers.size(), expected[index].second.size());
        for (std::size_t at = 0; at < verified.declaration_specifiers.size() && at < expected[index].second.size();
             ++at) {
            CPPL_CHECK_EQ(std::string(stream.spelling(verified.declaration_specifiers[at])),
                          expected[index].second[at]);
        }
        CPPL_CHECK(verified.static_member == (index < 4));
    }
}

// SPEC: WORD-015, UNSAFE-002
// `verified pure` states both modifiers together, the one after the other
// (GRAMMAR.md 6, 7), and an unsafe function is never verified: either word
// after an ordinary specifier that follows `verified` is refused, never read as
// part of the return type.
CPPL_TEST(a_cppl_modifier_after_an_ordinary_specifier_following_verified_is_refused) {
    for (const char* text : {"verified static pure unsigned f(unsigned x) ensures (result == x) { return x; }\n",
                             "verified inline unsafe unsigned f(unsigned x) ensures (result == x) { return x; }\n"}) {
        Recognized result;
        recognize(text, result);
        CPPL_CHECK(result.engine.has_errors());
        CPPL_CHECK(result.syntax.verified_functions.empty());
    }
    // A type named `pure` after a specifier is the return type it names.
    Recognized named;
    recognize("verified const pure f(unsigned x) ensures (result.v == x) { return {x}; }\n", named);
    CPPL_CHECK(!named.engine.has_errors());
    CPPL_CHECK_EQ(named.syntax.verified_functions.size(), std::size_t{1});
}

// SPEC: WORD-015
// A trailing return type, after the parameter list or after its qualifiers,
// states the type of `result`; a virt-specifier after it is no part of it.
CPPL_TEST(a_trailing_return_type_is_the_type_of_result) {
    const std::string text = "verified auto f(unsigned x) -> unsigned ensures (result == x) { return x; }\n"
                             "struct S {\n"
                             "    unsigned v;\n"
                             "    verified auto g() const noexcept -> unsigned ensures (result == v) { return v; }\n"
                             "    verified auto h() const -> unsigned final ensures (result == v) { return v; }\n"
                             "    verified unsigned k() const ensures (result == v) { return v; }\n"
                             "};\n";
    const cppl::frontend::TokenStream stream = cppl::frontend::lex(text, "main.cpp");
    cppl::diagnostics::Engine engine;
    const cppl::frontend::Syntax syntax = cppl::frontend::recognize(stream, engine);
    CPPL_CHECK(!engine.has_errors());
    CPPL_CHECK_EQ(syntax.verified_functions.size(), std::size_t{4});
    if (syntax.verified_functions.size() == 4) {
        for (std::size_t index = 0; index < 3; ++index) {
            CPPL_CHECK_EQ(std::string(stream.spelling(syntax.verified_functions[index].trailing_return)),
                          std::string("unsigned"));
        }
        CPPL_CHECK_EQ(syntax.verified_functions[3].trailing_return.length, std::size_t{0});
    }
}

// SPEC: CLASS-003, CLASS-012
// A member function whose first parameter is an explicit object parameter,
// `this C& self` (C++23), has no implicit object: the `this` opening it is
// recorded, and the parameters are the list as written. One whose explicit
// object's type is deduced is a member function template.
CPPL_TEST(an_explicit_object_parameter_is_recorded_and_a_deduced_one_is_a_template) {
    const std::string text =
        "struct C {\n"
        "    unsigned n;\n"
        "    verified unsigned get(this const C& self) ensures (result == self.n) { return self.n; }\n"
        "    verified unsigned at(unsigned k) const ensures (result == k) { return k; }\n"
        "};\n";
    const cppl::frontend::TokenStream stream = cppl::frontend::lex(text, "main.cpp");
    cppl::diagnostics::Engine engine;
    const cppl::frontend::Syntax syntax = cppl::frontend::recognize(stream, engine);
    CPPL_CHECK(!engine.has_errors());
    CPPL_CHECK_EQ(syntax.verified_functions.size(), std::size_t{2});
    if (syntax.verified_functions.size() == 2) {
        CPPL_CHECK_EQ(std::string(stream.spelling(syntax.verified_functions[0].explicit_object)), std::string("this"));
        CPPL_CHECK_EQ(std::string(stream.spelling(syntax.verified_functions[0].parameters)),
                      std::string("this const C& self"));
        CPPL_CHECK_EQ(syntax.verified_functions[1].explicit_object.length, std::size_t{0});
    }

    for (const char* deduced : {"struct C { unsigned n; verified unsigned get(this auto&& self) ensures (result == "
                                "self.n) { return self.n; } };\n",
                                "struct C { unsigned n; verified unsigned get(this const auto& self, unsigned k) "
                                "ensures (result == k) { return k; } };\n"}) {
        Recognized result;
        recognize(deduced, result);
        CPPL_CHECK(!result.engine.has_errors());
        CPPL_CHECK_EQ(result.syntax.verified_functions.size(), std::size_t{1});
        if (result.syntax.verified_functions.size() == 1) {
            const auto& member = result.syntax.verified_functions[0];
            CPPL_CHECK(member.explicit_object.length != 0);
            CPPL_CHECK(member.templated());
            CPPL_CHECK_EQ(member.placeholders.size(), std::size_t{1});
        }
    }
}

// SPEC: TEMPLATE-001
// Each parameter whose type holds a placeholder is recorded with its
// type-constraint. An `auto` introducing a trailing return type, or written in a
// default argument, is none, and a constraint naming an earlier parameter is
// marked as one to state after the list.
CPPL_TEST(a_placeholder_parameter_makes_a_function_a_template) {
    const std::string text = "verified unsigned f(const C<int> auto& a, auto (*g)(int) -> int, auto&&... rest, int n = "
                             "pick([](auto v) { return v; })) ensures (result == 0u) { return 0u; }\n";
    const cppl::frontend::TokenStream stream = cppl::frontend::lex(text, "main.cpp");
    cppl::diagnostics::Engine engine;
    const cppl::frontend::Syntax syntax = cppl::frontend::recognize(stream, engine);
    CPPL_CHECK(!engine.has_errors());
    CPPL_CHECK_EQ(syntax.verified_functions.size(), std::size_t{1});
    if (syntax.verified_functions.size() == 1) {
        const auto& placeholders = syntax.verified_functions[0].placeholders;
        CPPL_CHECK(syntax.verified_functions[0].templated());
        CPPL_CHECK_EQ(placeholders.size(), std::size_t{2});
        if (placeholders.size() == 2) {
            CPPL_CHECK_EQ(std::string(stream.spelling(placeholders[0].span)), std::string("C<int> auto"));
            CPPL_CHECK_EQ(std::string(stream.spelling(placeholders[0].constraint)), std::string("C<int>"));
            CPPL_CHECK(!placeholders[0].pack);
            CPPL_CHECK_EQ(std::string(stream.spelling(placeholders[1].span)), std::string("auto"));
            CPPL_CHECK_EQ(placeholders[1].constraint.length, std::size_t{0});
            CPPL_CHECK(placeholders[1].pack);
        }
    }

    Recognized late;
    recognize("verified unsigned f(unsigned x, C<decltype(x)> auto y, C<ns::x> auto z) ensures (result == x) { return "
              "x; }\n",
              late);
    CPPL_CHECK(!late.engine.has_errors());
    CPPL_CHECK_EQ(late.syntax.verified_functions.size(), std::size_t{1});
    if (late.syntax.verified_functions.size() == 1) {
        const auto& placeholders = late.syntax.verified_functions[0].placeholders;
        CPPL_CHECK_EQ(placeholders.size(), std::size_t{2});
        if (placeholders.size() == 2) {
            CPPL_CHECK(placeholders[0].names_parameter);
            CPPL_CHECK(!placeholders[1].names_parameter);
        }
    }
}

// SPEC: TEMPLATE-001, CONTRACT-005
// A definition without a template header is found for a declaration whose
// parameters make it a template, by the types of its parameters whatever they
// are called. A call, and a function declared inside another, is none.
CPPL_TEST(a_definition_apart_is_read_for_a_placeholder_parameter) {
    const std::string text = "namespace n {\n"
                             "struct S { unsigned n; verified bool at(auto x, C<decltype(x)> auto y) const ensures "
                             "(result); verified bool at(auto x) const ensures (result); };\n"
                             "bool S::at(auto a, C<decltype(a)> auto b) const { return at(a); }\n"
                             "bool S::at(auto) const { return true; }\n"
                             "const bool seen = S{1u}.at(2u);\n"
                             "}\n";
    const cppl::frontend::TokenStream stream = cppl::frontend::lex(text, "main.cpp");
    cppl::diagnostics::Engine engine;
    const cppl::frontend::Syntax syntax = cppl::frontend::recognize(stream, engine);
    CPPL_CHECK(!engine.has_errors());
    CPPL_CHECK_EQ(syntax.verified_functions.size(), std::size_t{2});
    CPPL_CHECK_EQ(syntax.template_definitions.size(), std::size_t{2});
    if (syntax.verified_functions.size() == 2 && syntax.template_definitions.size() == 2) {
        for (std::size_t index = 0; index < 2; ++index) {
            const auto& definition = syntax.template_definitions[index];
            CPPL_CHECK_EQ(definition.class_name, std::string("S"));
            CPPL_CHECK_EQ(definition.template_header.length, std::size_t{0});
            CPPL_CHECK_EQ(definition.signature, syntax.verified_functions[index].signature);
            CPPL_CHECK(text.substr(definition.declaration_offset).starts_with("bool S::at"));
        }
        CPPL_CHECK(syntax.template_definitions[0].signature != syntax.template_definitions[1].signature);
    }
}

// SPEC: VERIFIED-009, TEMPLATE-001
// The `auto` of a return type C++ deduces is recorded, and one a trailing
// return type stands for is not. A template deduces a type of its own for each
// specialization, so it is refused.
CPPL_TEST(a_deduced_return_type_is_recorded) {
    for (const char* text : {"verified auto f(unsigned x) ensures (result == x) { return x; }\n",
                             "verified static const auto f(unsigned x) ensures (result == x) { return x; }\n",
                             "verified decltype(auto) f(unsigned x) ensures (result == x) { return x; }\n",
                             "verified auto f(unsigned x) -> decltype(auto) ensures (result == x) { return x; }\n",
                             ("struct S { unsigned n; verified operator auto() const ensures (result == n) { return n; "
                              "} };\n")}) {
        const std::string owned = text;
        const cppl::frontend::TokenStream stream = cppl::frontend::lex(owned, "main.cpp");
        cppl::diagnostics::Engine engine;
        const cppl::frontend::Syntax syntax = cppl::frontend::recognize(stream, engine);
        CPPL_CHECK(!engine.has_errors());
        CPPL_CHECK_EQ(syntax.verified_functions.size(), std::size_t{1});
        if (syntax.verified_functions.size() == 1) {
            CPPL_CHECK_EQ(std::string(stream.spelling(syntax.verified_functions[0].deduced_result)),
                          std::string("auto"));
        }
    }

    Recognized written;
    recognize("verified auto f(unsigned x) -> unsigned ensures (result == x) { return x; }\n", written);
    CPPL_CHECK(!written.engine.has_errors());
    CPPL_CHECK_EQ(written.syntax.verified_functions.size(), std::size_t{1});
    if (written.syntax.verified_functions.size() == 1) {
        CPPL_CHECK_EQ(written.syntax.verified_functions[0].deduced_result.length, std::size_t{0});
    }

    for (const char* text : {"template <typename T> verified auto f(T x) ensures (result == x) { return x; }\n",
                             "verified auto f(auto x) ensures (result == x) { return x; }\n",
                             "template <typename T> struct S { verified auto f(T x) ensures (result == x) { return x; "
                             "} };\n"}) {
        Recognized refused;
        recognize(text, refused);
        CPPL_CHECK(refused.engine.has_errors());
    }
}

// SPEC: CONTRACT-011, CLASS-004, WORD-015
// A constructor states no return type, so `verified` before it, after any
// ordinary specifier, introduces it: it is recognized as a verified constructor
// rather than handed to Clang as an unknown type.
CPPL_TEST(a_verified_constructor_after_ordinary_specifiers_is_recognized) {
    for (const char* text : {"struct Meter { verified Meter(unsigned v) : value(v) {} unsigned value; };\n",
                             "struct Meter { verified constexpr Meter(unsigned v) : value(v) {} unsigned value; };\n",
                             "struct Meter { verified explicit Meter(unsigned v) : value(v) {} unsigned value; };\n",
                             "struct Meter { verified inline explicit Meter() : value(0u) {} unsigned value; };\n"}) {
        Recognized result;
        recognize(text, result);
        CPPL_CHECK(!result.engine.has_errors());
        CPPL_CHECK_EQ(result.syntax.verified_functions.size(), std::size_t{1});
        if (result.syntax.verified_functions.size() == 1) {
            const auto& constructor = result.syntax.verified_functions[0];
            CPPL_CHECK(constructor.constructor);
            CPPL_CHECK(constructor.member);
            CPPL_CHECK_EQ(constructor.function_name, std::string("Meter"));
            CPPL_CHECK_EQ(constructor.return_type.length, std::size_t{0});
        }
    }
}

// SPEC: CONTRACT-012, CLASS-005, WORD-017
// A destructor states no return type either: `verified` before it, after the
// specifiers a destructor admits, is recognized, named by its `~` (SPEC.md
// CONTRACT-012). Whether it is virtual is Clang's to say.
CPPL_TEST(a_verified_destructor_after_ordinary_specifiers_is_recognized) {
    for (const char* text : {"struct Zero { verified ~Zero() {} };\n", "struct Zero { verified inline ~Zero() {} };\n",
                             "struct Zero { verified ~Zero() ensures (true) {} unsigned value; };\n",
                             "struct Zero { verified virtual ~Zero() expects (value == 0u) {} unsigned value; };\n",
                             "struct Zero { verified ~Zero() ensures (true); };\nZero::~Zero() {}\n"}) {
        Recognized result;
        recognize(text, result);
        CPPL_CHECK(!result.engine.has_errors());
        CPPL_CHECK_EQ(result.syntax.verified_functions.size(), std::size_t{1});
        if (result.syntax.verified_functions.size() == 1) {
            const auto& destructor = result.syntax.verified_functions[0];
            CPPL_CHECK(destructor.destructor);
            CPPL_CHECK(!destructor.constructor);
            CPPL_CHECK(destructor.member);
            CPPL_CHECK_EQ(destructor.function_name, std::string("~Zero"));
            CPPL_CHECK_EQ(destructor.return_type.length, std::size_t{0});
        }
    }
}

// SPEC: EXCEPT-001, CLASS-004, CLASS-005, CLASS-015
// The body of a constructor or a destructor may be a function-try-block, a
// constructor's mem-initializers standing between its `try` and its block: it
// opens inside that block's brace and closes past the last handler.
CPPL_TEST(a_verified_special_member_takes_a_function_try_block) {
    for (const char* written :
         {"struct Meter { verified Meter(unsigned v) try : value{v}, other(v) {/*in*/} catch (int) {} catch (...) {}"
          "/*out*/ unsigned value; unsigned other; };\n",
          "struct Zero { verified ~Zero() expects (true) try {/*in*/} catch (...) { return; }/*out*/ };\n"}) {
        const std::string text = written;
        Recognized result;
        recognize(text, result);
        CPPL_CHECK(!result.engine.has_errors());
        CPPL_CHECK_EQ(result.syntax.verified_functions.size(), std::size_t{1});
        for (const cppl::frontend::VerifiedFunction& member : result.syntax.verified_functions) {
            CPPL_CHECK(member.function_try);
            CPPL_CHECK_EQ(member.body_open, text.find("/*in*/"));
            CPPL_CHECK_EQ(member.body_end, text.find("/*out*/"));
        }
    }
}

// SPEC: CONTRACT-005, CONTRACT-012, CLASS-015, WORD-015
// A constructor or a destructor defined outside its class inherits the contract
// its declaration states: each is refused, after any ordinary specifier, rather
// than handed to Clang as an unknown type.
CPPL_TEST(a_verified_out_of_line_special_member_is_refused) {
    for (const char* text :
         {"struct Meter { Meter(unsigned v); unsigned value; };\nverified Meter::Meter(unsigned v) : value(v) {}\n",
          "namespace n { struct M { M(); int v; }; }\nverified inline n::M::M() : v(0) {}\n",
          "struct Zero { ~Zero(); };\nverified Zero::~Zero() {}\n"}) {
        Recognized result;
        recognize(text, result);
        CPPL_CHECK(result.engine.has_errors());
        CPPL_CHECK(result.syntax.verified_functions.empty());
    }
}

// SPEC: WORD-015, CONSTRUCT-063
// A conversion function has no return type either, so the word before
// `explicit` or before its conversion-function-id is the specifier, and the
// function is verified whichever of `explicit` and the word comes first.
CPPL_TEST(a_verified_conversion_function_is_verified_in_either_specifier_order) {
    for (const char* text : {"struct Flag { verified explicit operator bool() const { return true; } };\n",
                             "struct Flag { explicit verified operator bool() const { return true; } };\n",
                             "struct Meter { verified operator unsigned() const { return 1u; } };\n"}) {
        Recognized result;
        recognize(text, result);
        CPPL_CHECK(!result.engine.has_errors());
        CPPL_CHECK_EQ(result.syntax.verified_functions.size(), std::size_t{1});
    }
}

// SPEC: WORD-008, WORD-017
// A constructor's mem-initializers follow `:` and belong to its body, so a
// member named `expects` initialized there is no clause, whatever specifier
// leads the constructor. A trailing return type names its type first, so a
// clause word that begins it, after cv-qualifiers or after `::`, is that type.
CPPL_TEST(a_mem_initializer_or_a_trailing_return_type_named_like_a_clause_is_no_clause) {
    for (const char* text : {
             "struct S { int expects; explicit S(int a) : expects(a) {} };\n",
             "struct S { int ensures; constexpr S() : ensures(1) {} };\n",
             "struct S { int decreases; inline S(int a) : decreases(a) {} };\n",
             "struct S { int ensures; explicit constexpr S(int v) noexcept : ensures(v) {} };\n",
             "struct S { int a, expects; explicit S(int v) : a(v), expects(v) {} };\n",
             "auto pick() -> ensures (&)[3] { return table; }\n",
             "inline auto maker() -> ensures (*)(int) { return make; }\n",
             "static auto none() -> expects (*)() { return nullptr; }\n",
             "auto constant() -> const ensures (&)[3] { return table; }\n",
             "auto qualified() -> ns::decreases (&)[2] { return measures; }\n",
             "struct H { auto member() const -> ensures (&)[3] { return table; } };\n",
         }) {
        Recognized result;
        recognize(text, result);
        CPPL_CHECK(result.engine.diagnostics().empty());
        CPPL_CHECK(result.syntax.empty());
    }
}

// SPEC: WORD-017
// A clause after a trailing return type that has named its type, or before a
// constructor's `:`, is still a clause.
CPPL_TEST(a_clause_after_a_named_trailing_return_type_or_before_mem_initializers_is_read) {
    Recognized result;
    recognize("verified auto f(unsigned x) -> unsigned ensures (result == x) { return x; }\n"
              "struct S { int m; explicit S(int a) expects (a > 0) : m(a) {} };\n",
              result);
    CPPL_CHECK(!result.engine.has_errors());
    CPPL_CHECK_EQ(result.syntax.verified_functions.size(), std::size_t{1});
    CPPL_CHECK_EQ(result.syntax.verified_functions[0].clauses.size(), std::size_t{1});
    CPPL_CHECK_EQ(result.syntax.unchecked_clauses.size(), std::size_t{1});
    CPPL_CHECK_EQ(result.syntax.unchecked_clauses[0].function_name, std::string("S"));
}

// SPEC: WORD-008
// A clause word called as a function inside an expression is that function:
// a statement or an initializer is no declaration whose clauses follow a call.
CPPL_TEST(clause_words_called_inside_expressions_stay_ordinary_calls) {
    Recognized result;
    recognize("int proves(int t) { return t; }\n"
              "int ensures(int t) { return t; }\n"
              "int expects(int t) { return t; }\n"
              "int f(int w) { return w; }\n"
              "int g() { return f(1) + proves(0); }\n"
              "int h() { int x = f(1) + ensures(0); return x; }\n"
              "int k(int y) { y = f(1) - expects(0); return y * f(2) * ensures(1); }\n"
              "int m() { if (f(1) == proves(1)) return 0; throw f(2) + proves(2); }\n"
              "template <class T = int> T n(T t) { return t + f(1) + ensures(1); }\n",
              result);
    CPPL_CHECK(result.engine.diagnostics().empty());
    CPPL_CHECK(result.syntax.unchecked_clauses.empty());
    CPPL_CHECK(result.syntax.verified_functions.empty());

    // A declaration's own clauses are still read, also after a template header
    // whose default argument holds an `=`.
    Recognized templated;
    recognize("template <class T = int> inline T twice(T x) expects (x > 0) { return x + x; }\n", templated);
    CPPL_CHECK_EQ(templated.syntax.unchecked_clauses.size(), std::size_t{1});
    Recognized plain;
    recognize("inline int thrice(int x) expects (x > 0) { return x + x + x; }\n", plain);
    CPPL_CHECK_EQ(plain.syntax.unchecked_clauses.size(), std::size_t{1});

    // Attributes keep their C++ placement (GRAMMAR.md 40): the declaration
    // they lead still owns its clauses, once, wherever it stands.
    Recognized attributed;
    recognize("[[nodiscard]] static int first(int x) expects (x > 0);\n"
              "int g();\n"
              "[[nodiscard]] [[deprecated(\"old\")]] inline int second(int x) expects (x > 0) { return x; }\n"
              "__attribute__((pure)) int third(int x) expects (x > 0);\n"
              "struct S { [[nodiscard]] int get() const expects (true) { return 0; }\n"
              "           [[deprecated]] S(int a) expects (a > 0) {} };\n",
              attributed);
    const std::vector<std::string> names{"first", "second", "third", "get", "S"};
    CPPL_CHECK_EQ(attributed.syntax.unchecked_clauses.size(), names.size());
    for (std::size_t i = 0; i < attributed.syntax.unchecked_clauses.size() && i < names.size(); ++i) {
        CPPL_CHECK_EQ(attributed.syntax.unchecked_clauses[i].function_name, names[i]);
        CPPL_CHECK_EQ(attributed.syntax.unchecked_clauses[i].clauses.size(), std::size_t{1});
    }
    // So does a declarator with a qualified, pointer or reference type, and a
    // template's declaration is read from the token after its header.
    Recognized typed;
    recognize("namespace std { using size_t = decltype(sizeof 0); }\n"
              "std::size_t count(int x) expects (x > 0);\n"
              "const int* pointer(int x) expects (x > 0);\n"
              "int& reference(int& x) expects (x > 0);\n"
              "template <class T>\n"
              "[[nodiscard]] T twice(T x) expects (x > 0);\n"
              "template <class T, class U = int>\n"
              "T twice(T x, U y) expects (x > y);\n"
              "template <int N> struct Box {};\n"
              "Box<1 + 1> boxed(int x) expects (x > 0);\n",
              typed);
    const std::vector<std::string> typed_names{"count", "pointer", "reference", "twice", "twice", "boxed"};
    const std::vector<std::uint32_t> typed_lines{2, 3, 4, 6, 8, 10};
    CPPL_CHECK_EQ(typed.syntax.unchecked_clauses.size(), typed_names.size());
    for (std::size_t i = 0; i < typed.syntax.unchecked_clauses.size() && i < typed_names.size(); ++i) {
        CPPL_CHECK_EQ(typed.syntax.unchecked_clauses[i].function_name, typed_names[i]);
        CPPL_CHECK_EQ(typed.syntax.unchecked_clauses[i].keyword_location.line, typed_lines[i]);
        CPPL_CHECK_EQ(typed.syntax.unchecked_clauses[i].keyword_location.column, std::uint32_t{1});
    }
}

// SPEC: WORD-008. No C++L word is reserved (GRAMMAR.md 53): each names a
// namespace, a function, a parameter, a member, a local, a label and a type of
// ordinary C++, and a local of a verified body, and none of it is read as C++L.
CPPL_TEST(every_cppl_word_stays_an_ordinary_cpp_name) {
    // Each `$` of a pattern spells the word.
    const auto spelled = [](std::string_view pattern, std::string_view word) {
        std::string text;
        for (const char c : pattern) {
            if (c == '$')
                text.append(word);
            else
                text.push_back(c);
        }
        return text;
    };
    std::string misread;
    for (const std::string_view word : cppl::frontend::cppl_words()) {
        Recognized ordinary;
        recognize(
            spelled("namespace $ {\nint $(int $) { return $; }\n}\n"
                    "struct Holder { int $; int get() const { return $; } };\n"
                    "int use(int $) {\n    if ($ > 0)\n        goto $;\n    $ = $::$($) + 1;\n$:\n    return $;\n}\n"
                    "namespace types {\nstruct $ { int v; };\n"
                    "inline int make() {\n    $ value{1};\n    return value.v;\n}\n}\n",
                    word),
            ordinary);
        if (!ordinary.engine.diagnostics().empty() || !ordinary.syntax.empty())
            misread.append(" ordinary:").append(word);
        Recognized verified;
        recognize(spelled("verified int keep(int a)\n    expects (a > 0 && a < 100)\n    ensures (result == a)\n{\n"
                          "    int $ = a;\n    $ = $ + 0;\n    return $;\n}\n",
                          word),
                  verified);
        const auto& syntax = verified.syntax;
        if (!verified.engine.diagnostics().empty() || syntax.verified_functions.size() != 1 || !syntax.laws.empty() ||
            !syntax.proofs.empty() || !syntax.loops.empty() || !syntax.path_contradictions.empty() ||
            !syntax.path_splits.empty() || !syntax.unsafe_blocks.empty() || !syntax.ghost_declarations.empty() ||
            !syntax.validations.empty() || !syntax.unchecked_clauses.empty())
            misread.append(" verified:").append(word);
    }
    if (!misread.empty())
        cppl::testing::fail(__FILE__, __LINE__, "read as C++L:" + misread);
}

CPPL_TEST(the_pure_specifier_is_attached_to_its_function) {
    Recognized result;
    recognize("pure int identity(int x) {\n    return x;\n}\n", result);

    CPPL_CHECK(!result.engine.has_errors());
    CPPL_CHECK_EQ(result.syntax.pure_markers.size(), std::size_t{1});
    CPPL_CHECK_EQ(result.syntax.pure_markers[0].function_name, std::string("identity"));
    CPPL_CHECK_EQ(result.syntax.pure_markers[0].function_location.line, 1u);
}

CPPL_TEST(a_law_without_a_proposition_is_rejected) {
    Recognized result;
    recognize("law incomplete(int x)\n    expects (x > 0);\n", result);

    CPPL_CHECK(result.engine.has_errors());
    CPPL_CHECK(result.syntax.laws.empty());
}

CPPL_TEST(a_law_with_two_propositions_is_rejected) {
    Recognized result;
    recognize("law twice(int x)\n    proves (x == x)\n    ensures (x == x);\n", result);

    CPPL_CHECK(result.engine.has_errors());
    CPPL_CHECK(result.syntax.laws.empty());
}

// SPEC: LAW-001, LAW-002, LAW-004. A diagnostic alone cannot prevent
// downstream clients of the syntax tree from seeing a truncated assumption.
CPPL_TEST(a_malformed_law_leaves_neither_a_statement_nor_its_body) {
    for (const std::string prefix : {"law ", "trusted law "}) {
        for (const std::string suffix : {
                 "expects (x > 0) expects (x > 2) proves (x > 0) proves (x > 2);",
                 "proves (x > 0) expects (x > 0);",
                 "proves (x == x) proves (x > 0);",
                 "proves (x == x) ensures (x == x);",
                 "proves (x == x) expects (x > 0) { refl; }",
                 "proves (x == x) proves",
                 "proves (x == x) expects (",
                 "proves (x == x)",
                 "proves (/* missing */);",
                 "expects (/* missing */) proves (x == x);",
             }) {
            Recognized result;
            std::string source = prefix;
            source += "bad(int x) ";
            source += suffix;
            recognize(source, result);
            CPPL_CHECK(result.engine.has_errors());
            CPPL_CHECK(result.syntax.laws.empty());
            CPPL_CHECK(result.syntax.proofs.empty());
        }
    }
}

// SPEC: LAW-001, PROOF-001. Recovery preserves the following proof's owner.
CPPL_TEST(an_earlier_error_does_not_discard_the_next_inline_law) {
    Recognized result;
    recognize("trusted law bad(int x) proves (x > 0) expects (x > 0);\n"
              "proof empty(int x) proves (/* comment */) { refl; }\n"
              "law kept(int x) proves (x == x) { refl; }\n",
              result);
    CPPL_CHECK_EQ(result.engine.error_count(), std::size_t{2});
    CPPL_CHECK_EQ(result.syntax.laws.size(), std::size_t{1});
    CPPL_CHECK_EQ(result.syntax.proofs.size(), std::size_t{1});
    CPPL_CHECK(result.syntax.laws.front().name == "kept");
    CPPL_CHECK(!result.syntax.laws.front().trusted);
    CPPL_CHECK(result.syntax.proofs.front().inline_law == 0);
}

// One defect, one error at its own token: a second `proves` is refused at that
// clause, a refused proof statement at that statement, a token where the end
// of the declaration belongs at that token, and none also as a defect of the
// whole declaration. A body that states nothing is still refused.
CPPL_TEST(a_malformed_part_has_one_error_at_its_own_token) {
    const auto single = [](const std::string& text, std::uint32_t line, std::uint32_t column, std::string_view reason) {
        Recognized result;
        recognize(text, result);
        CPPL_CHECK_EQ(result.engine.error_count(), std::size_t{1});
        CPPL_CHECK(result.syntax.laws.empty());
        CPPL_CHECK(result.syntax.proofs.empty());
        if (result.engine.diagnostics().empty())
            return;
        const auto& error = result.engine.diagnostics().front();
        CPPL_CHECK_EQ(error.location.line, line);
        CPPL_CHECK_EQ(error.location.column, column);
        CPPL_CHECK(error.message.find(reason) != std::string::npos);
    };
    single("law twice(int x)\n    proves (x == x) proves (x > 0);\n", 2, 21, "use one 'proves' clause");
    single("law twice(int x)\n    proves (x == x) proves (x > 0) { refl; }\n", 2, 21, "use one 'proves' clause");
    single("law global(unsigned y)\n    proves (y + 0u == y)\n{\n    exact ::algebra::zero_right(y);\n}\n", 4, 5,
           "WORD-014");
    single("law empty(unsigned y)\n    proves (y == y)\n{\n}\n", 3, 1, "a Law proof body must supply evidence");
    single("law tail(int a)\n    proves (a == a) extra;\n", 2, 21, "a law declaration ends with ';'");
    single("law tail(int a)\n    proves (a == a)", 2, 20, "a law declaration ends with ';'");
    single("verified int f(int a)\n    expects (a > 0) extra\n    ensures (result == a)\n{\n    return a;\n}\n", 2, 21,
           "'extra' cannot follow the clauses of verified function 'f'");
    single("verified int f(int a)\n    expects (a > 0)\n    ensure (result == a)\n{\n    return a;\n}\n", 3, 5,
           "'ensure' cannot follow the clauses of verified function 'f'");

    // C++ declarations of a type named `verified` stay C++.
    Recognized objects;
    recognize("struct verified { verified(int); };\nverified v(1), w(2);\nverified make(int x);\n", objects);
    CPPL_CHECK(!objects.engine.has_errors());
    CPPL_CHECK(objects.syntax.verified_functions.empty());
}

CPPL_TEST(a_trusted_law_is_recognized_as_an_explicit_assumption) {
    Recognized result;
    recognize("trusted law assumed(int x)\n    proves (x == x);\n", result);

    CPPL_CHECK(!result.engine.has_errors());
    CPPL_CHECK(result.syntax.laws.size() == 1);
    CPPL_CHECK(result.syntax.laws[0].trusted);
    CPPL_CHECK(result.syntax.laws[0].name == "assumed");
}

CPPL_TEST(an_ordinary_law_is_not_trusted) {
    Recognized result;
    recognize("law ordinary(int x)\n    proves (x == x);\n", result);

    CPPL_CHECK(!result.engine.has_errors());
    CPPL_CHECK(result.syntax.laws.size() == 1);
    CPPL_CHECK(!result.syntax.laws[0].trusted);
}

// The span the projector blanks must cover `trusted` as well, or the keyword
// reaches Clang as ordinary C++ and the declaration fails to parse.
CPPL_TEST(a_trusted_law_span_covers_its_keyword) {
    Recognized result;
    const std::string text = "trusted law assumed(int x)\n    proves (x == x);\n";
    recognize(text, result);

    CPPL_CHECK(result.syntax.laws.size() == 1);
    CPPL_CHECK(result.syntax.laws[0].range.span.offset == 0);
    CPPL_CHECK(text.substr(result.syntax.laws[0].range.span.offset, 7) == "trusted");
}
