// Projection and erasure properties.
//
// The runtime program must be the scanned program with C++L-only spans removed
// and nothing else changed. That property is what makes a C++17 target stay
// C++17: erasure can only delete, so it cannot introduce a construct from a
// later standard (COMPATIBILITY.md, TRUST.md 29).

#include "cppl/diagnostics/diagnostic.hpp"
#include "cppl/erasure/erase.hpp"
#include "cppl/frontend/projection.hpp"
#include "cppl/frontend/syntax.hpp"
#include "cppl/frontend/token.hpp"
#include "cppl/source/location.hpp"
#include "cppl/source/projection.hpp"
#include "cppl/testing/test.hpp"
#include "projection_test_support.hpp"

#include <algorithm>
#include <cstddef>
#include <cstdint>
#include <string>
#include <string_view>
#include <vector>

using namespace projection_test_detail;

namespace {

std::size_t count_newlines(std::string_view text) {
    return static_cast<std::size_t>(std::ranges::count(text, '\n'));
}

// The projection of `text`, a unit without a syntax error, its generated names
// beginning with `p_`. What the projection refuses is in its diagnostics.
cppl::frontend::Projection projected(const std::string& text) {
    cppl::diagnostics::Engine engine;
    const cppl::frontend::TokenStream stream = cppl::frontend::lex(text, "main.cpp");
    const cppl::frontend::Syntax syntax = cppl::frontend::recognize(stream, engine);
    CPPL_CHECK(!engine.has_errors());
    cppl::frontend::ProjectionOptions options;
    options.generated_prefix = "p_";
    return cppl::frontend::project(stream, syntax, options);
}

} // namespace

CPPL_TEST(physical_declarations_stay_distinct_when_displayed_locations_repeat) {
    const std::string source = "#line 1 \"same.cpp\"\n"
                               "verified unsigned a() ensures (result == 0u) {return 0u;}"
                               "law same() proves (0u == 0u);\n"
                               "#line 1 \"same.cpp\"\n"
                               "verified unsigned b() ensures (result == 1u) {return 1u;}"
                               "namespace B {law same() proves (1u == 1u);}\n"
                               "#line 5 \"same.cpp\"\n"
                               "pure unsigned c() {return 2u;}\n"
                               "#line 5 \"same.cpp\"\n"
                               "pure unsigned d() {return 3u;}";
    cppl::diagnostics::Engine engine;
    const auto stream = cppl::frontend::lex(source, "input.cpp");
    const auto syntax = cppl::frontend::recognize(stream, engine);
    const auto projection = cppl::frontend::project(stream, syntax, {});
    CPPL_CHECK(!engine.has_errors());
    CPPL_CHECK_EQ(projection.declaration_offsets.size(), 4u);
    CPPL_CHECK_EQ(projection.specification_functions.size(), 2u);
    CPPL_CHECK(projection.specification_functions[0].analysis_offset !=
               projection.specification_functions[1].analysis_offset);
    for (const auto& declaration : projection.declaration_offsets) {
        CPPL_CHECK_EQ(source[declaration.original], projection.analysis[declaration.analysis]);
        CPPL_CHECK_EQ(projection.declaration_offset(declaration.original), declaration.analysis);
    }
    for (const auto& law : projection.specification_functions) {
        CPPL_CHECK_EQ(projection.analysis.substr(law.analysis_offset, law.name.size()), law.name);
    }
    CPPL_CHECK(!projection.declaration_offset(source.size()).has_value());
    const auto erased = cppl::erasure::erase(stream, syntax, projection, engine);
    CPPL_CHECK(erased.report.only_deletions);
    CPPL_CHECK(erased.report.lines_preserved);
    CPPL_CHECK(!engine.has_errors());
}

CPPL_TEST(the_runtime_program_only_loses_text) {
    cppl::diagnostics::Engine engine;
    const cppl::frontend::TokenStream stream = cppl::frontend::lex(kUnit, "main.cpp");
    const cppl::frontend::Syntax syntax = cppl::frontend::recognize(stream, engine);
    const cppl::frontend::Projection projection =
        cppl::frontend::project(stream, syntax, cppl::frontend::ProjectionOptions{});

    CPPL_CHECK(!engine.has_errors());
    CPPL_CHECK_EQ(projection.runtime.size(), kUnit.size());
    CPPL_CHECK_EQ(count_newlines(projection.runtime), count_newlines(kUnit));

    for (std::size_t offset = 0; offset < kUnit.size(); ++offset) {
        if (projection.runtime[offset] != kUnit[offset]) {
            CPPL_CHECK_EQ(projection.runtime[offset], ' ');
        }
    }
}

CPPL_TEST(every_runtime_token_is_an_original_token_in_its_original_place) {
    cppl::diagnostics::Engine engine;
    const cppl::frontend::TokenStream stream = cppl::frontend::lex(kUnit, "main.cpp");
    const cppl::frontend::Syntax syntax = cppl::frontend::recognize(stream, engine);
    const cppl::frontend::Projection projection =
        cppl::frontend::project(stream, syntax, cppl::frontend::ProjectionOptions{});

    const cppl::frontend::TokenStream runtime = cppl::frontend::lex(projection.runtime, "main.cpp");

    std::size_t original_index = 0;
    for (const cppl::frontend::Token& token : runtime.tokens()) {
        if (token.kind == cppl::frontend::TokenKind::EndOfFile) {
            continue;
        }
        bool matched = false;
        while (original_index < stream.tokens().size()) {
            const cppl::frontend::Token& candidate = stream.tokens()[original_index++];
            if (candidate.span.offset == token.span.offset && candidate.text == token.text &&
                candidate.line == token.line && candidate.column == token.column) {
                matched = true;
                break;
            }
        }
        CPPL_CHECK(matched);
    }
}

CPPL_TEST(the_runtime_program_carries_no_formal_syntax) {
    cppl::diagnostics::Engine engine;
    const cppl::frontend::TokenStream stream = cppl::frontend::lex(kUnit, "main.cpp");
    const cppl::frontend::Syntax syntax = cppl::frontend::recognize(stream, engine);
    const cppl::frontend::Projection projection =
        cppl::frontend::project(stream, syntax, cppl::frontend::ProjectionOptions{});

    const cppl::frontend::TokenStream runtime = cppl::frontend::lex(projection.runtime, "main.cpp");
    for (const cppl::frontend::Token& token : runtime.tokens()) {
        CPPL_CHECK(token.text != "law");
        CPPL_CHECK(token.text != "ensures");
        CPPL_CHECK(token.text != "pure");
        CPPL_CHECK(token.text != "proof");
        CPPL_CHECK(token.text != "proves");
        CPPL_CHECK(token.text != "refl");
        CPPL_CHECK(token.text != "exact");
        CPPL_CHECK(token.text != "expects");
        CPPL_CHECK(token.text != "assume");
        CPPL_CHECK(token.text != "rewrite");
    }
}

CPPL_TEST(the_analysis_program_carries_the_proposition_for_clang_to_resolve) {
    cppl::diagnostics::Engine engine;
    const cppl::frontend::TokenStream stream = cppl::frontend::lex(kUnit, "main.cpp");
    const cppl::frontend::Syntax syntax = cppl::frontend::recognize(stream, engine);
    const cppl::frontend::Projection projection =
        cppl::frontend::project(stream, syntax, cppl::frontend::ProjectionOptions{});

    CPPL_CHECK_EQ(projection.specification_functions.size(), std::size_t{3});
    // A law is projected under its own name, so a proof can name it through
    // C++ lookup (GRAMMAR.md 46), from a namespace ordinary code never looks
    // into (SPEC.md LAW-008).
    CPPL_CHECK_EQ(projection.specification_functions[0].name, std::string("identity_returns_input"));
    CPPL_CHECK(projection.analysis.find("bool identity_returns_input(int x)") != std::string::npos);
    CPPL_CHECK(projection.analysis.find("identity(x) == x") != std::string::npos);
    CPPL_CHECK(projection.analysis.find("#line") != std::string::npos);
}

// SPEC: VERIFIED-009
// A postcondition over a deduced result is stated once Clang gave its type, and
// is left out until then. The program keeps the `auto` either way.
CPPL_TEST(a_postcondition_waits_for_the_type_its_result_is_deduced_as) {
    const std::string text = "verified auto f(unsigned x) ensures (result == x) { return x; }\n";
    const cppl::frontend::TokenStream stream = cppl::frontend::lex(text, "main.cpp");
    cppl::diagnostics::Engine engine;
    const cppl::frontend::Syntax syntax = cppl::frontend::recognize(stream, engine);
    CPPL_CHECK(!engine.has_errors());

    cppl::frontend::ProjectionOptions options;
    const cppl::frontend::Projection asked = cppl::frontend::project(stream, syntax, options);
    CPPL_CHECK(asked.analysis.find("result") == std::string::npos);

    options.deduced_results[0] = "unsigned int";
    const cppl::frontend::Projection stated = cppl::frontend::project(stream, syntax, options);
    CPPL_CHECK(stated.analysis.find("unsigned int result") != std::string::npos);
    CPPL_CHECK(stated.analysis.find("result == x") != std::string::npos);
    CPPL_CHECK(stated.analysis.find("auto f(unsigned x)") != std::string::npos);
    CPPL_CHECK(stated.runtime.find("auto f(unsigned x)") != std::string::npos);
}

// SPEC: TEMPLATE-001
// A type-constraint naming a parameter is stated after the list that declares
// it, over the named type parameter and, for a pack, every element of it, and
// beside the requires-clause written there. The program keeps the constraint
// where it was written.
CPPL_TEST(a_constraint_naming_a_parameter_is_stated_after_the_parameters) {
    const std::string text = "verified bool f(unsigned x, C<decltype(x)> auto y) ensures (result) { return true; }\n"
                             "verified bool g(unsigned x, C<decltype(x)> auto... y) requires (P || Q) ensures (result) "
                             "{ return true; }\n";
    const cppl::frontend::TokenStream stream = cppl::frontend::lex(text, "main.cpp");
    cppl::diagnostics::Engine engine;
    const cppl::frontend::Syntax syntax = cppl::frontend::recognize(stream, engine);
    CPPL_CHECK(!engine.has_errors());

    cppl::frontend::ProjectionOptions options;
    options.generated_prefix = "p_";
    const cppl::frontend::Projection projection = cppl::frontend::project(stream, syntax, options);
    CPPL_CHECK(projection.analysis.find("template <typename p_auto_0_0>") != std::string::npos);
    CPPL_CHECK(projection.analysis.find("requires C<p_auto_0_0, decltype ( x ) >") != std::string::npos);
    CPPL_CHECK(projection.analysis.find("(C<p_auto_1_0, decltype ( x ) > && ...) && (") != std::string::npos);
    CPPL_CHECK(projection.runtime.find("f(unsigned x, C<decltype(x)> auto y)") != std::string::npos);
}

// SPEC: STDMODEL-020, TEMPLATE-001
// The template arguments written in an explicit instantiation reach Clang in a
// reference to the specialization, by the type the instantiation declares, so an
// overloaded name is resolved as C++ resolves it there. An instantiation that
// leaves its arguments to be deduced writes none. Nor is a reference written to
// a template that is not verified, or to a member, whose name may have no access
// there. The program keeps the instantiations and gains nothing.
CPPL_TEST(the_arguments_of_an_explicit_instantiation_reach_clang_in_a_reference) {
    const std::string text = "template <class T> verified T same(T x) ensures (result == x) { return x; }\n"
                             "template <class T> T other(T x) { return x; }\n"
                             "struct Box { template <class T> verified T keep(T x) ensures (result == x) { return x; } "
                             "};\n"
                             "template int same<int>(int);\n"
                             "template long (same<long>)(long);\n"
                             "template char ::same<char>(char);\n"
                             "template short same(short);\n"
                             "template bool same<>(bool);\n"
                             "template int other<int>(int);\n"
                             "template int Box::keep<int>(int);\n";
    const cppl::frontend::TokenStream stream = cppl::frontend::lex(text, "main.cpp");
    cppl::diagnostics::Engine engine;
    const cppl::frontend::Syntax syntax = cppl::frontend::recognize(stream, engine);
    CPPL_CHECK(!engine.has_errors());
    CPPL_CHECK_EQ(syntax.explicit_instantiations.size(), std::size_t{7});

    cppl::frontend::ProjectionOptions options;
    options.generated_prefix = "p_";
    const cppl::frontend::Projection projection = cppl::frontend::project(stream, syntax, options);
    const cppl::frontend::TokenStream analysis = cppl::frontend::lex(projection.analysis, "main.cpp");
    // The declaration of the reference `name`, its tokens run together, and the
    // line and the column at which what it refers to stands, which are those of
    // the instantiation, so an argument is refused where it was written.
    const auto reference = [&](const std::string& name) {
        const std::vector<cppl::frontend::Token>& tokens = analysis.tokens();
        std::string declaration;
        std::string place;
        bool named = false;
        for (std::size_t at = 1; at < tokens.size() && !(named && tokens[at - 1].is_punctuator(";")); ++at) {
            if (tokens[at].is_identifier("static") && !named) {
                declaration.clear();
            }
            named = named || tokens[at].is_identifier(name);
            if (named && tokens[at - 1].is_punctuator("&")) {
                const cppl::source::SourceLocation location = analysis.location_of(tokens[at]);
                place = std::to_string(location.line) + ":" + std::to_string(location.column);
            }
            declaration += tokens[at].text;
        }
        return named ? place + " " + declaration : std::string{};
    };
    CPPL_CHECK_EQ(reference("p_instantiate_0"), std::string("4:14 staticint(*p_instantiate_0)(int)=&same<int>;"));
    CPPL_CHECK_EQ(reference("p_instantiate_1"), std::string("5:16 staticlong((*p_instantiate_1))(long)=&same<long>;"));
    CPPL_CHECK_EQ(reference("p_instantiate_2"), std::string("6:15 staticautop_instantiate_2=&::same<char>;"));
    for (const char* unwritten : {"p_instantiate_3", "p_instantiate_4", "p_instantiate_5", "p_instantiate_6"}) {
        CPPL_CHECK(projection.analysis.find(unwritten) == std::string::npos);
    }
    CPPL_CHECK(projection.runtime.find("p_instantiate") == std::string::npos);
    CPPL_CHECK(projection.runtime.find("template long (same<long>)(long);\ntemplate char ::same<char>(char);\n") !=
               std::string::npos);
}

CPPL_TEST(the_analysis_program_carries_the_proposition_a_proof_claims) {
    cppl::diagnostics::Engine engine;
    const cppl::frontend::TokenStream stream = cppl::frontend::lex(kUnit, "main.cpp");
    const cppl::frontend::Syntax syntax = cppl::frontend::recognize(stream, engine);
    const cppl::frontend::Projection projection =
        cppl::frontend::project(stream, syntax, cppl::frontend::ProjectionOptions{});

    CPPL_CHECK_EQ(projection.proof_functions.size(), std::size_t{3});
    const std::string& name = projection.proof_functions[0].name;
    CPPL_CHECK(projection.analysis.find(name) != std::string::npos);
    CPPL_CHECK(projection.analysis.find("identity_returns_input(x)") != std::string::npos);

    // The proof statements are C++L and are never projected into C++.
    CPPL_CHECK(projection.analysis.find("refl") == std::string::npos);
    CPPL_CHECK(projection.analysis.find("exact") == std::string::npos);
}

CPPL_TEST(the_analysis_program_carries_each_term_a_proof_instantiates_at) {
    cppl::diagnostics::Engine engine;
    const cppl::frontend::TokenStream stream = cppl::frontend::lex(kUnit, "main.cpp");
    const cppl::frontend::Syntax syntax = cppl::frontend::recognize(stream, engine);
    const cppl::frontend::Projection projection =
        cppl::frontend::project(stream, syntax, cppl::frontend::ProjectionOptions{});

    CPPL_CHECK(projection.proof_functions[0].argument_names.empty());
    CPPL_CHECK_EQ(projection.proof_functions[1].argument_names.size(), std::size_t{1});

    // The term is emitted as an ordinary C++ expression for Clang to resolve,
    // with the type it is given deduced from the expression itself.
    const std::string& argument = projection.proof_functions[1].argument_names[0];
    const std::size_t emitted = projection.analysis.find("static decltype(auto) " + argument + "()");
    CPPL_CHECK(emitted != std::string::npos);
    CPPL_CHECK(projection.analysis.find("return (", emitted) != std::string::npos);
}

CPPL_TEST(the_analysis_program_carries_the_premise_a_law_supposes) {
    cppl::diagnostics::Engine engine;
    const cppl::frontend::TokenStream stream = cppl::frontend::lex(kUnit, "main.cpp");
    const cppl::frontend::Syntax syntax = cppl::frontend::recognize(stream, engine);
    const cppl::frontend::Projection projection =
        cppl::frontend::project(stream, syntax, cppl::frontend::ProjectionOptions{});

    // Only the law that states one has a premise function, and it is generated
    // rather than named after the law: the law's own name states what it
    // concludes.
    CPPL_CHECK(projection.specification_functions[0].premise_name.empty());
    CPPL_CHECK(projection.specification_functions[1].premise_name.empty());

    const std::string& premise = projection.specification_functions[2].premise_name;
    CPPL_CHECK(!premise.empty());
    CPPL_CHECK(premise != projection.specification_functions[2].name);
    CPPL_CHECK(projection.analysis.find("bool " + premise + "(int x)") != std::string::npos);
}

// SPEC: CXX-004, WORD-006. The simple proof must not pay for, or
// require a later C++ dialect for, an unused subject-type probe.
CPPL_TEST(case_helpers_belong_only_to_proofs_that_use_them) {
    const auto project = [](std::string_view input) {
        cppl::diagnostics::Engine engine;
        const auto stream = cppl::frontend::lex(input, "subject.cpp");
        const auto syntax = cppl::frontend::recognize(stream, engine);
        CPPL_CHECK(!engine.has_errors());
        CPPL_CHECK_EQ(syntax.proofs.size(), std::size_t{1});
        return cppl::frontend::project(stream, syntax, cppl::frontend::ProjectionOptions{}).analysis;
    };
    const auto simple = project("proof identity(unsigned x) proves (x == x) { refl; }\n");
    CPPL_CHECK(!simple.contains("binding_type_"));
    CPPL_CHECK(!simple.contains("completes_"));
    CPPL_CHECK(!simple.contains("decltype"));
    const auto split = project("proof branches(unsigned x) proves (x == x) {\n"
                               "  let h : x == x = { induction x; }\n"
                               "  induction x;\n"
                               "}\n");
    const auto first = split.find("binding_type_");
    CPPL_CHECK(first != std::string::npos);
    CPPL_CHECK(first < split.find("case_"));
    CPPL_CHECK(first == split.rfind("binding_type_"));
}

CPPL_TEST(the_analysis_program_carries_the_proposition_a_statement_assumes) {
    cppl::diagnostics::Engine engine;
    const cppl::frontend::TokenStream stream = cppl::frontend::lex(kUnit, "main.cpp");
    const cppl::frontend::Syntax syntax = cppl::frontend::recognize(stream, engine);
    const cppl::frontend::Projection projection =
        cppl::frontend::project(stream, syntax, cppl::frontend::ProjectionOptions{});

    CPPL_CHECK(projection.proof_functions[0].assumption_names.empty());
    CPPL_CHECK_EQ(projection.proof_functions[2].assumption_names.size(), std::size_t{1});

    const std::string& assumed = projection.proof_functions[2].assumption_names[0];
    CPPL_CHECK(projection.analysis.find("static decltype(auto) " + assumed + "(int x)") != std::string::npos);

    // The statement itself stays C++L: what reaches Clang is the proposition
    // the statement names, never the statement.
    const cppl::frontend::TokenStream analysis = cppl::frontend::lex(projection.analysis, "main.cpp");
    for (const cppl::frontend::Token& token : analysis.tokens()) {
        CPPL_CHECK(token.text != "assume");
    }
}

// SPEC: LAW-008
CPPL_TEST(a_law_is_declared_where_ordinary_code_cannot_look) {
    const std::string source = "# 1 \"main.cpp\"\n"
                               "int pick(long) { return 2; }\n"
                               "law pick(int x)\n"
                               "    proves (x == x);\n"
                               "namespace geo {\n"
                               "law area(int x)\n"
                               "    proves (x == x);\n"
                               "proof pick_here(int x)\n"
                               "    proves (pick(x))\n"
                               "{\n"
                               "    refl;\n"
                               "}\n"
                               "int use() { return pick(0L); }\n"
                               "}\n";
    cppl::diagnostics::Engine engine;
    const auto stream = cppl::frontend::lex(source, "main.cpp");
    const auto syntax = cppl::frontend::recognize(stream, engine);
    const auto projection = cppl::frontend::project(stream, syntax, {});
    CPPL_CHECK(!engine.has_errors());
    CPPL_CHECK_EQ(projection.specification_functions.size(), std::size_t{2});

    // Walk the analysis text's scopes. Each Law's name stands directly in a
    // namespace with a reserved name, and a formal namespace is nominated only
    // from inside another one: ordinary code never looks into one.
    const auto analysis = cppl::frontend::lex(projection.analysis, "main.cpp");
    const auto& tokens = analysis.tokens();
    std::vector<std::string> scopes;
    std::vector<std::string> nominated_from;
    std::vector<std::string> enclosing_laws;
    for (std::size_t index = 0; index < tokens.size(); ++index) {
        const auto& token = tokens[index];
        if (token.is_punctuator("{")) {
            const bool named = index >= 2 && tokens[index - 2].is_identifier("namespace");
            scopes.push_back(named ? std::string(tokens[index - 1].text) : std::string("{"));
            continue;
        }
        if (token.is_punctuator("}") && !scopes.empty()) {
            scopes.pop_back();
            continue;
        }
        if (token.is_identifier("using") && index + 2 < tokens.size() && tokens[index + 1].is_identifier("namespace") &&
            tokens[index + 2].text.starts_with("__cppl_formal_")) {
            nominated_from.push_back(scopes.empty() ? std::string() : scopes.back());
        }
        for (const auto& law : projection.specification_functions) {
            if (token.span.offset == law.analysis_offset) {
                enclosing_laws.push_back(scopes.empty() ? std::string() : scopes.back());
            }
        }
    }
    CPPL_CHECK_EQ(enclosing_laws.size(), std::size_t{2});
    for (const std::string& scope : enclosing_laws) {
        CPPL_CHECK(scope.starts_with("__cppl_formal_"));
    }
    // The global Law and the one in `geo` are in different formal namespaces.
    if (enclosing_laws.size() == 2) {
        CPPL_CHECK(enclosing_laws[0] != enclosing_laws[1]);
    }
    // The proof in `geo` sees the global Law: its formal namespace nominates
    // the global one, and nothing else nominates any.
    CPPL_CHECK(!nominated_from.empty());
    for (const std::string& scope : nominated_from) {
        CPPL_CHECK(scope.starts_with("__cppl_formal_"));
    }

    // The runtime program is untouched by any of it.
    const auto erased = cppl::erasure::erase(stream, syntax, projection, engine);
    CPPL_CHECK(erased.report.preserved());
    CPPL_CHECK(erased.runtime.find("__cppl_") == std::string_view::npos);
}

// SPEC: FORALL-002, FORALL-003. `->` is C++ member access in every clause,
// with or without a connective beside it. A C++ template angle next to
// operator== is not implication.
CPPL_TEST(canonical_arrows_preserve_cpp_operands_and_associativity) {
    const std::string source = "law grouped(bool a, bool b) proves ((a ==> b));\n"
                               "law members(Node* p, Node* q) proves (p->ready ==> q->ready);\n"
                               "law chain(bool a, bool b, bool c) proves (a ==> b ==> c);\n"
                               "law equiv(bool a, bool b, bool c) proves (a <==> b ==> c);\n"
                               "law template_id() proves (accept<operator==>());\n"
                               "law compare(int a, int b) proves ((a <=> b) == 0);\n"
                               "law access(Node* p) proves (p->ready && !(p->next->ready) || p -> ready);\n";
    cppl::diagnostics::Engine engine;
    const auto stream = cppl::frontend::lex(source, "arrows.cpp");
    const auto syntax = cppl::frontend::recognize(stream, engine);
    const auto projection = cppl::frontend::project(stream, syntax, cppl::frontend::ProjectionOptions{});
    CPPL_CHECK(!engine.has_errors());
    CPPL_CHECK(projection.diagnostics.empty());
    const auto& probes = projection.proposition_probes;
    // Only composite propositions produce probes. The two C++ expressions
    // must reach Clang unchanged in the ordinary declaration projection.
    CPPL_CHECK_EQ(syntax.laws.size(), std::size_t{7});
    CPPL_CHECK_EQ(probes.size(), std::size_t{4});
    using Kind = cppl::source::ProjectionKind;
    for (std::size_t i = 0; i < 2; ++i) {
        const auto& shape = probes.at(i).shape;
        CPPL_CHECK(shape.kind == Kind::Implication);
        CPPL_CHECK(shape.children.at(0).kind == Kind::Expression);
        CPPL_CHECK(shape.children.at(1).kind == Kind::Expression);
    }
    CPPL_CHECK(probes.at(2).shape.kind == Kind::Implication);
    CPPL_CHECK(probes.at(2).shape.children.at(1).kind == Kind::Implication);
    CPPL_CHECK(probes.at(3).shape.kind == Kind::Equivalence);
    CPPL_CHECK(probes.at(3).shape.children.at(1).kind == Kind::Implication);
    CPPL_CHECK(projection.analysis.contains("accept<operator==>()"));
    CPPL_CHECK(projection.analysis.contains("(a <=> b) == 0"));
    // No connective splits it: the whole clause is one C++ expression.
    CPPL_CHECK(projection.analysis.contains("p->ready && !(p->next->ready) || p -> ready"));
}

CPPL_TEST(formal_connectives_are_recorded_with_specification_precedence) {
    // Equivalence is looser than implication, which is looser than `&&`, and a
    // chain of equivalences states its grouping with parentheses (GRAMMAR.md
    // 30, 33). Classical logic cannot tell the two groupings of a chain apart,
    // so the recorded shape is what pins that the projector kept the written one.
    const std::string source =
        "# 1 \"main.cpp\"\n"
        "law loosest(unsigned x)\n"
        "    proves (Eq<unsigned>(x, x) && Eq<unsigned>(x, x) ==> Eq<unsigned>(x, x) <==> Eq<unsigned>(x, x));\n"
        "law chained(unsigned x)\n"
        "    proves ((Eq<unsigned>(x, x) <==> Eq<unsigned>(x, x)) <==> Eq<unsigned>(x, x));\n"
        "law between(unsigned x)\n"
        "    proves (Eq<unsigned>(x, x) && Eq<unsigned>(x, x) || Eq<unsigned>(x, x) ==> Eq<unsigned>(x, x));\n"
        "int main() { return 0; }\n";

    cppl::diagnostics::Engine engine;
    const cppl::frontend::TokenStream stream = cppl::frontend::lex(source, "main.cpp");
    const cppl::frontend::Syntax syntax = cppl::frontend::recognize(stream, engine);
    const cppl::frontend::Projection projection =
        cppl::frontend::project(stream, syntax, cppl::frontend::ProjectionOptions{});

    CPPL_CHECK(projection.diagnostics.empty());
    CPPL_CHECK_EQ(projection.proposition_probes.size(), std::size_t{3});

    using Kind = cppl::source::ProjectionKind;
    const cppl::source::ProjectionShape& loosest = projection.proposition_probes[0].shape;
    CPPL_CHECK(loosest.kind == Kind::Equivalence);
    CPPL_CHECK_EQ(loosest.children.size(), std::size_t{2});
    CPPL_CHECK(loosest.children[0].kind == Kind::Implication);
    CPPL_CHECK(loosest.children[0].children[0].kind == Kind::Conjunction);
    CPPL_CHECK(loosest.children[0].children[1].kind == Kind::Equality);
    CPPL_CHECK(loosest.children[1].kind == Kind::Equality);

    const cppl::source::ProjectionShape& chained = projection.proposition_probes[1].shape;
    CPPL_CHECK(chained.kind == Kind::Equivalence);
    CPPL_CHECK(chained.children[0].kind == Kind::Equivalence);
    CPPL_CHECK(chained.children[1].kind == Kind::Equality);

    // `||` stands between them: looser than `&&`, tighter than `==>`.
    const cppl::source::ProjectionShape& between = projection.proposition_probes[2].shape;
    CPPL_CHECK(between.kind == Kind::Implication);
    CPPL_CHECK(between.children[0].kind == Kind::Disjunction);
    CPPL_CHECK(between.children[0].children[0].kind == Kind::Conjunction);
    CPPL_CHECK(between.children[0].children[1].kind == Kind::Equality);
    CPPL_CHECK(between.children[1].kind == Kind::Equality);
}

CPPL_TEST(erasure_reports_the_properties_it_checked) {
    cppl::diagnostics::Engine engine;
    const cppl::frontend::TokenStream stream = cppl::frontend::lex(kUnit, "main.cpp");
    const cppl::frontend::Syntax syntax = cppl::frontend::recognize(stream, engine);
    const cppl::frontend::Projection projection =
        cppl::frontend::project(stream, syntax, cppl::frontend::ProjectionOptions{});

    const cppl::erasure::Erased erased = cppl::erasure::erase(stream, syntax, projection, engine);

    CPPL_CHECK(erased.report.only_deletions);
    CPPL_CHECK(erased.report.lines_preserved);
    CPPL_CHECK(erased.report.erased_spans == 7);
    CPPL_CHECK(erased.report.erased_bytes > 0);
    CPPL_CHECK(!engine.has_errors());
}

CPPL_TEST(a_unit_without_formal_syntax_is_left_untouched) {
    const std::string ordinary = "int main() { return 0; }\n";

    cppl::diagnostics::Engine engine;
    const cppl::frontend::TokenStream stream = cppl::frontend::lex(ordinary, "main.cpp");
    const cppl::frontend::Syntax syntax = cppl::frontend::recognize(stream, engine);

    CPPL_CHECK(syntax.empty());

    const cppl::frontend::Projection projection =
        cppl::frontend::project(stream, syntax, cppl::frontend::ProjectionOptions{});
    CPPL_CHECK_EQ(projection.runtime, ordinary);
    CPPL_CHECK_EQ(projection.analysis, ordinary);
}

CPPL_TEST(contracts_erase_without_changing_runtime_values_or_source_locations) {
    const std::string text = "verified unsigned f(unsigned x)\n"
                             "expects (x == 0u)\nensures (result == 0u)\n{ return x; } "
                             "verified unsigned g(unsigned y) ensures (result == y) { return y; }\n"
                             "int result = 7;\n";
    cppl::diagnostics::Engine engine;
    const auto stream = cppl::frontend::lex(text, "contracts.cpp");
    const auto syntax = cppl::frontend::recognize(stream, engine);
    const auto projection = cppl::frontend::project(stream, syntax, {});
    const auto erased = cppl::erasure::erase(stream, syntax, projection, engine);
    CPPL_CHECK(!engine.has_errors());
    CPPL_CHECK(erased.report.only_deletions);
    CPPL_CHECK(erased.report.lines_preserved);
    CPPL_CHECK_EQ(projection.contract_functions.size(), std::size_t{2});
    CPPL_CHECK(projection.runtime.find("int result = 7;") != std::string::npos);
    CPPL_CHECK(projection.runtime.find("return x;") != std::string::npos);
    CPPL_CHECK(projection.runtime.find("return y;") != std::string::npos);

    const auto analysis = cppl::frontend::lex(projection.analysis, "contracts.cpp");
    for (const auto& function : syntax.verified_functions) {
        bool found = false;
        for (const auto& token : analysis.tokens()) {
            if (token.text == function.function_name) {
                const auto location = analysis.location_of(token);
                CPPL_CHECK_EQ(location.line, function.function_location.line);
                CPPL_CHECK_EQ(location.column, function.function_location.column);
                found = true;
            }
        }
        CPPL_CHECK(found);
    }
}

CPPL_TEST(loop_invariants_leave_the_runtime_and_reach_clang_inside_the_body) {
    // One 'invariant' clause states both conjuncts (SPEC.md 11.5,
    // CONTRACT-003); the loop rule splits the conjunction into its own
    // entry and preservation obligations further down the pipeline.
    const std::string text = "verified unsigned f(unsigned n) ensures (result == n) {\n"
                             "    unsigned i = 0u;\n"
                             "    while (i < n)\n"
                             "        invariant (i <= n && i >= 0u) { i = i + 1u; }\n"
                             "    return i;\n"
                             "}\n";
    cppl::diagnostics::Engine engine;
    const auto stream = cppl::frontend::lex(text, "loops.cpp");
    const auto syntax = cppl::frontend::recognize(stream, engine);
    CPPL_CHECK(!engine.has_errors());
    CPPL_CHECK_EQ(syntax.loops.size(), std::size_t{1});
    CPPL_CHECK_EQ(syntax.loops[0].invariants.size(), std::size_t{1});
    const auto projection = cppl::frontend::project(stream, syntax, {});
    const auto erased = cppl::erasure::erase(stream, syntax, projection, engine);
    CPPL_CHECK(!engine.has_errors());
    CPPL_CHECK(erased.report.only_deletions);
    CPPL_CHECK(erased.report.lines_preserved);
    CPPL_CHECK(projection.runtime.find("invariant") == std::string::npos);
    CPPL_CHECK(projection.runtime.find("while (i < n)") != std::string::npos);
    CPPL_CHECK(projection.runtime.find("{ i = i + 1u; }") != std::string::npos);
    CPPL_CHECK_EQ(projection.loop_invariants.size(), std::size_t{1});
    for (const auto& marker : projection.loop_invariants) {
        CPPL_CHECK(projection.analysis.find("bool " + marker.name + " = (") != std::string::npos);
    }
    // The body's own statements keep their line and column in the analysis.
    const auto analysis = cppl::frontend::lex(projection.analysis, "loops.cpp");
    bool found = false;
    for (const auto& token : analysis.tokens()) {
        if (token.text == "i" && analysis.location_of(token).line == 4 && analysis.location_of(token).column == 41) {
            found = true;
        }
    }
    CPPL_CHECK(found);
}

CPPL_TEST(a_loop_measure_leaves_the_runtime_and_reaches_clang_as_a_value) {
    // A `decreases` measure resolves in the loop head's scope like an
    // invariant, but it is an integer rather than a condition, so it is
    // declared `auto` and keeps the type the expression already has.
    const std::string text = "verified unsigned f(unsigned n) ensures (result == n) {\n"
                             "    unsigned i = 0u;\n"
                             "    while (i < n)\n"
                             "        invariant (i <= n)\n"
                             "        decreases (n - i) { i = i + 1u; }\n"
                             "    return i;\n"
                             "}\n";
    cppl::diagnostics::Engine engine;
    const auto stream = cppl::frontend::lex(text, "loops.cpp");
    const auto syntax = cppl::frontend::recognize(stream, engine);
    CPPL_CHECK(!engine.has_errors());
    CPPL_CHECK_EQ(syntax.loops.size(), std::size_t{1});
    CPPL_CHECK(syntax.loops[0].decreases.has_value());

    const auto projection = cppl::frontend::project(stream, syntax, {});
    const auto erased = cppl::erasure::erase(stream, syntax, projection, engine);
    CPPL_CHECK(!engine.has_errors());
    CPPL_CHECK(erased.report.only_deletions);

    // The clause is proof-only: nothing of it survives into the program.
    CPPL_CHECK(projection.runtime.find("decreases") == std::string::npos);
    CPPL_CHECK(projection.runtime.find("invariant") == std::string::npos);
    CPPL_CHECK(projection.runtime.find("while (i < n)") != std::string::npos);

    // One invariant marker and one measure marker reach Clang.
    CPPL_CHECK_EQ(projection.loop_invariants.size(), std::size_t{2});
    std::size_t measures = 0;
    for (const auto& marker : projection.loop_invariants) {
        if (marker.measure) {
            ++measures;
            CPPL_CHECK(projection.analysis.find("auto " + marker.name + " = (") != std::string::npos);
        } else {
            CPPL_CHECK(projection.analysis.find("bool " + marker.name + " = (") != std::string::npos);
        }
    }
    CPPL_CHECK_EQ(measures, std::size_t{1});
}

CPPL_TEST(a_function_try_block_reaches_clang_as_the_statement_of_a_body) {
    const std::string text = "template <typename T>\n"
                             "verified T f(T x) ensures (result == x) try {\n"
                             "    return g(x);\n"
                             "} catch (int) {\n"
                             "    return x;\n"
                             "} catch (...) {\n"
                             "    throw;\n"
                             "}\n"
                             "verified void h(unsigned& x) noexcept try { x = 0u; } catch (...) {}\n"
                             "int after;\n";
    cppl::diagnostics::Engine engine;
    const auto stream = cppl::frontend::lex(text, "blocks.cpp");
    const auto syntax = cppl::frontend::recognize(stream, engine);
    CPPL_CHECK(!engine.has_errors());
    CPPL_CHECK_EQ(syntax.verified_functions.size(), std::size_t{2});
    CPPL_CHECK_EQ(syntax.verified_functions[0].body_end, text.find("\nverified void h"));
    CPPL_CHECK_EQ(syntax.verified_functions[1].body_end, text.find("\nint after"));
    const auto projection = cppl::frontend::project(stream, syntax, {});
    const auto erased = cppl::erasure::erase(stream, syntax, projection, engine);
    CPPL_CHECK(!engine.has_errors());
    CPPL_CHECK(erased.report.only_deletions);
    CPPL_CHECK(projection.runtime.find("T f(T x)") != std::string::npos);
    CPPL_CHECK(projection.runtime.find(" try {\n    return g(x);\n} catch (int) {\n") != std::string::npos);

    const std::string& analysis = projection.analysis;
    CPPL_CHECK(analysis.find("\n    throw;\n}}") != std::string::npos);
    CPPL_CHECK(analysis.find("catch (...) {}}") != std::string::npos);
    CPPL_CHECK_EQ(std::ranges::count(analysis, '{'), std::ranges::count(analysis, '}'));

    // The `try` keeps its line and column behind the brace written before it.
    const auto lexed = cppl::frontend::lex(analysis, "blocks.cpp");
    const std::size_t tries =
        static_cast<std::size_t>(std::ranges::count_if(lexed.tokens(), [&](const cppl::frontend::Token& token) {
            const auto at = lexed.location_of(token);
            return token.text == "try" && ((at.line == 2 && at.column == 41) || (at.line == 9 && at.column == 39));
        }));
    CPPL_CHECK_EQ(tries, std::size_t{2});
}

// The handlers of a constructor's or a destructor's function-try-block do what
// no statement of a body does, so it reaches Clang as it is written.
CPPL_TEST(a_special_member_keeps_its_function_try_block) {
    const std::string text = "struct Meter {\n"
                             "    verified Meter(unsigned v) ensures (value == v) try : value(v) {\n"
                             "    } catch (...) {}\n"
                             "    verified ~Meter() ensures (true) try {\n"
                             "    } catch (...) { return; }\n"
                             "    unsigned value;\n"
                             "};\n";
    cppl::diagnostics::Engine engine;
    const auto stream = cppl::frontend::lex(text, "members.cpp");
    const auto syntax = cppl::frontend::recognize(stream, engine);
    CPPL_CHECK(!engine.has_errors());
    CPPL_CHECK_EQ(syntax.verified_functions.size(), std::size_t{2});
    const auto projection = cppl::frontend::project(stream, syntax, {});
    const std::string& analysis = projection.analysis;
    CPPL_CHECK(analysis.find("try : value(v) {\n    } catch (...) {}") != std::string::npos);
    CPPL_CHECK(analysis.find("catch (...) {}}") == std::string::npos);
    CPPL_CHECK(analysis.find("try {\n    } catch (...) { return; }") != std::string::npos);
    CPPL_CHECK(analysis.find("return; }}") == std::string::npos);
    CPPL_CHECK_EQ(std::ranges::count(analysis, '{'), std::ranges::count(analysis, '}'));
}

CPPL_TEST(an_init_statement_in_a_head_reaches_clang_as_a_statement_before_it) {
    const std::string text = "verified unsigned f(unsigned x, unsigned n) ensures (true) {\n"
                             "    unsigned i = 0u;\n"
                             "    switch (unsigned y = x; y) {\n"
                             "        case 0u: switch (y = 2u; n) { default: break; } break;\n"
                             "        default: return y;\n"
                             "    }\n"
                             "    for (i = 1u; unsigned v : values)\n"
                             "        invariant (i <= 1u) { i = v; }\n"
                             "    for (unsigned k = 0u; k < n; ++k) { i = k; }\n"
                             "    for (i = 2u; unsigned v : values) if (v) ++i; else while (v < i) { --i; } i = 4u;\n"
                             "    for (i = 2u; unsigned v : values) do { ++i; } while (i < v);\n"
                             "    switch (i = 3u; n) case 0u: return i;\n"
                             "    return i;\n"
                             "}\n";
    cppl::diagnostics::Engine engine;
    const auto stream = cppl::frontend::lex(text, "heads.cpp");
    const auto syntax = cppl::frontend::recognize(stream, engine);
    CPPL_CHECK(!engine.has_errors());
    const auto projection = cppl::frontend::project(stream, syntax, {});
    const auto erased = cppl::erasure::erase(stream, syntax, projection, engine);
    CPPL_CHECK(!engine.has_errors());
    CPPL_CHECK(erased.report.only_deletions);
    CPPL_CHECK(projection.runtime.find("    switch (unsigned y = x; y) {\n") != std::string::npos);
    CPPL_CHECK(projection.runtime.find("    for (i = 1u; unsigned v : values)\n") != std::string::npos);

    const std::string& analysis = projection.analysis;
    CPPL_CHECK(analysis.find("\n    {       unsigned y = x;\n#line 3 \"heads.cpp\"\n    switch (\n") !=
               std::string::npos);
    CPPL_CHECK(analysis.find("case 0u: {       y = 2u;\n#line 4 \"heads.cpp\"\n                 switch (\n") !=
               std::string::npos);
    CPPL_CHECK(analysis.find("\n    {    i = 1u;\n#line 7 \"heads.cpp\"\n    for (\n") != std::string::npos);
    CPPL_CHECK(analysis.find("\n    for (unsigned k = 0u; k < n; ++k) { i = k; }\n") != std::string::npos);
    // The block ends where the body does, whatever statement that is.
    CPPL_CHECK(analysis.find("{ --i; } }\n") != std::string::npos);
    // A body whose end is not delimited keeps its head.
    CPPL_CHECK(analysis.find("\n    for (i = 2u; unsigned v : values) do { ++i; } while (i < v);\n") !=
               std::string::npos);
    CPPL_CHECK(analysis.find("\n    switch (i = 3u; n) case 0u: return i;\n") != std::string::npos);
    CPPL_CHECK_EQ(std::ranges::count(analysis, '{'), std::ranges::count(analysis, '}'));

    // What follows each edit keeps its line and column.
    const auto lexed = cppl::frontend::lex(analysis, "heads.cpp");
    const auto stands = [&](std::string_view spelling, std::uint32_t line, std::uint32_t column) {
        return std::ranges::any_of(lexed.tokens(), [&](const cppl::frontend::Token& token) {
            const auto at = lexed.location_of(token);
            return token.text == spelling && at.line == line && at.column == column;
        });
    };
    CPPL_CHECK(stands("switch", 3, 5));
    CPPL_CHECK(stands("y", 3, 29));
    CPPL_CHECK(stands("n", 4, 34));
    CPPL_CHECK(stands("break", 4, 57));
    CPPL_CHECK(stands("v", 7, 27));
    CPPL_CHECK(stands("return", 13, 5));
}

CPPL_TEST(a_clause_expression_keeps_its_written_position_in_the_analysis) {
    // A diagnostic inside a clause points where the author wrote it, however
    // long the declaration generated around the expression is.
    const std::string text = "verified unsigned f(unsigned first_parameter, unsigned second_parameter)\n"
                             "    ensures (result == first_parameter)\n"
                             "{\n"
                             "    return first_parameter;\n"
                             "}\n";
    cppl::diagnostics::Engine engine;
    const auto stream = cppl::frontend::lex(text, "clauses.cpp");
    const auto syntax = cppl::frontend::recognize(stream, engine);
    CPPL_CHECK(!engine.has_errors());
    const auto projection = cppl::frontend::project(stream, syntax, {});
    const auto analysis = cppl::frontend::lex(projection.analysis, "clauses.cpp");
    bool result_found = false;
    bool parameter_found = false;
    for (const auto& token : analysis.tokens()) {
        const auto at = analysis.location_of(token);
        result_found = result_found || (token.text == "result" && at.line == 2 && at.column == 14);
        parameter_found = parameter_found || (token.text == "first_parameter" && at.line == 2 && at.column == 24);
    }
    CPPL_CHECK(result_found);
    CPPL_CHECK(parameter_found);
}

// SPEC: REFINE-015, REFINE-016, DEP-007
// A family whose base type names an index is refused and has no probe, so the
// probes after it stand one place before their refinement types. Each keeps its
// own offsets: where the analysis text declares its alias and its predicate.
CPPL_TEST(the_probe_after_a_refused_family_keeps_its_own_offsets) {
    const cppl::frontend::Projection projection = projected("type Row(unsigned n) = Cells<n> where (true);\n"
                                                            "type Small = unsigned where (self < 5u);\n"
                                                            "type Low(unsigned n) = unsigned where (self < n);\n");
    CPPL_CHECK_EQ(projection.diagnostics.size(), std::size_t{1});
    CPPL_CHECK_EQ(projection.refinement_probes.size(), std::size_t{2});
    CPPL_CHECK(!projection.refinement_probe(0).has_value());
    CPPL_CHECK_EQ(projection.refinement_probe(1).value_or(9), std::size_t{0});
    CPPL_CHECK_EQ(projection.refinement_probe(2).value_or(9), std::size_t{1});
    const auto analysis_at = [&](std::size_t offset) {
        return std::string_view(projection.analysis).substr(std::min(offset, projection.analysis.size()));
    };
    for (const cppl::frontend::RefinementProbe& probe : projection.refinement_probes) {
        CPPL_CHECK(analysis_at(probe.alias_offset).starts_with(probe.name + " = unsigned;"));
        CPPL_CHECK(analysis_at(probe.predicate_offset).starts_with(probe.probe + "(unsigned "));
    }
}

// SPEC: REFINE-015, DEP-007
// Only a name that the index list declares makes a base type depend on an index.
// An index may have none: the type it spells, in whatever form, is not one.
CPPL_TEST(a_base_type_depends_on_the_names_its_indices_declare) {
    // The index that the refusal of such a family names, `none` where the family
    // is accepted, and the whole message of any other refusal.
    const auto named = [](const std::string& indices, const std::string& base) {
        const cppl::frontend::Projection projection =
            projected("type R(" + indices + ") = " + base + " where (true);\n");
        std::string index = projection.diagnostics.empty() ? "none" : projection.diagnostics.front().message;
        const std::string_view names = "its base type names the index '";
        if (const std::size_t at = index.find(names); at != std::string::npos) {
            index.erase(0, at + names.size());
            index.erase(index.find('\''));
        }
        return index;
    };
    const std::string none = "none";
    CPPL_CHECK_EQ(named("unsigned", "unsigned"), none);
    CPPL_CHECK_EQ(named("Count", "Count"), none);
    CPPL_CHECK_EQ(named("unsigned long", "unsigned long"), none);
    CPPL_CHECK_EQ(named("unsigned __int128", "unsigned __int128"), none);
    CPPL_CHECK_EQ(named("std::size_t", "std::size_t"), none);
    CPPL_CHECK_EQ(named("const Count", "Count"), none);
    CPPL_CHECK_EQ(named("Count const", "Count"), none);
    CPPL_CHECK_EQ(named("enum Color", "enum Color"), none);
    CPPL_CHECK_EQ(named("struct Pair", "struct Pair"), none);
    CPPL_CHECK_EQ(named("union Word", "union Word"), none);
    CPPL_CHECK_EQ(named("Count*", "Count"), none);
    CPPL_CHECK_EQ(named("Cells<2>", "Cells<2>"), none);
    CPPL_CHECK_EQ(named("Count (*)(Count)", "Count"), none);
    CPPL_CHECK_EQ(named("unsigned n, Count = Count(3)", "Count"), none);
    CPPL_CHECK_EQ(named("unsigned n", "Cells<n>"), std::string("n"));
    CPPL_CHECK_EQ(named("unsigned, Count n = 3u", "Cells<n>"), std::string("n"));
    CPPL_CHECK_EQ(named("Count const n", "Cells<n>"), std::string("n"));
    CPPL_CHECK_EQ(named("enum Color c", "Cells<c>"), std::string("c"));
    CPPL_CHECK_EQ(named("Count n [[maybe_unused]]", "Cells<n>"), std::string("n"));
    CPPL_CHECK_EQ(named("const int bounds[2]", "Cells<bounds[0]>"), std::string("bounds"));
    CPPL_CHECK_EQ(named("Count (*make)(Count)", "decltype(make(1u))"), std::string("make"));
    CPPL_CHECK_EQ(named("class T", "T"), std::string("T"));
}

// SPEC: REFINE-015
// One index is one parameter of the predicate, however many commas its type or
// its default argument holds. The default argument belongs to the alias: `self`
// follows the indices and has none.
CPPL_TEST(each_index_is_one_parameter_of_the_predicate) {
    const cppl::frontend::Projection projection =
        projected("type Low(std::conditional_t<true, unsigned, int> n, unsigned = larger(2u, 3u)) = unsigned\n"
                  "    where (self < n);\n"
                  "type Small = unsigned where (self < 5u);\n");
    CPPL_CHECK(projection.diagnostics.empty());
    CPPL_CHECK_EQ(projection.refinement_probes.size(), std::size_t{2});
    CPPL_CHECK_EQ(projection.refinement_probes.front().index_count, std::size_t{2});
    CPPL_CHECK_EQ(projection.refinement_probes.back().index_count, std::size_t{0});
    CPPL_CHECK(projection.analysis.contains("template <std::conditional_t<true, unsigned, int> n, "
                                            "unsigned = larger(2u, 3u)> using Low = unsigned;"));
    CPPL_CHECK(projection.analysis.contains("p_refinement_0(std::conditional_t<true, unsigned, int> n, unsigned, "
                                            "unsigned self)"));
    CPPL_CHECK(projection.analysis.contains("p_refinement_1(unsigned self)"));
}

// SPEC: REFINE-015, DEP-006
// A symbolic application writes each index. One with fewer or more is the C++
// type as written, whose arguments, and the defaults of those left out, are
// Clang's to judge.
CPPL_TEST(a_symbolic_application_writes_each_index) {
    const auto kept_as_written = [](const std::string& application) {
        const std::string parameters = "(unsigned n, " + application + " i)";
        const cppl::frontend::Projection projection =
            projected("type Low(unsigned n, unsigned m = 3u) = unsigned where (self < n && self < m);\n"
                      "law low" +
                      parameters + " proves (i < n);\n");
        CPPL_CHECK(projection.diagnostics.empty());
        return projection.analysis.contains(parameters);
    };
    CPPL_CHECK(!kept_as_written("Low<n, 4u>"));
    CPPL_CHECK(kept_as_written("Low<n>"));
    CPPL_CHECK(kept_as_written("Low<n, 4u, n>"));
}
