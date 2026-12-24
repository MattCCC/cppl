// Recognizer tests (unit_recognizer_test): proof declarations, their
// statements and where each is written, and case arms.

#include "cppl/diagnostics/diagnostic.hpp"
#include "cppl/frontend/syntax.hpp"
#include "cppl/frontend/token.hpp"
#include "cppl/source/location.hpp"
#include "cppl/testing/test.hpp"
#include "recognizer_test_support.hpp"

#include <cstddef>
#include <cstdint>
#include <string>
#include <utility>
#include <vector>

using namespace recognizer_test_detail;

CPPL_TEST(a_proof_declaration_is_recognized) {
    Recognized result;
    recognize("proof holds(int x)\n    proves (identity_law(x))\n{\n    refl;\n}\n", result);

    CPPL_CHECK(!result.engine.has_errors());
    CPPL_CHECK_EQ(result.syntax.proofs.size(), std::size_t{1});
    CPPL_CHECK_EQ(result.syntax.proofs[0].name, std::string("holds"));
    CPPL_CHECK_EQ(result.syntax.proofs[0].statements.size(), std::size_t{1});
    CPPL_CHECK(result.syntax.proofs[0].statements[0].kind == cppl::frontend::ProofStatementKind::Reflexivity);
}

CPPL_TEST(a_proof_statement_naming_another_proof_is_recognized) {
    Recognized result;
    recognize("proof a(int x)\n    proves (first(x))\n{\n    refl;\n}\n"
              "proof b(int x)\n    proves (second(x))\n{\n    exact a;\n}\n"
              "proof c(int x)\n    proves (third(x))\n{\n    apply a;\n}\n",
              result);

    CPPL_CHECK(!result.engine.has_errors());
    CPPL_CHECK_EQ(result.syntax.proofs.size(), std::size_t{3});
    CPPL_CHECK(result.syntax.proofs[1].statements[0].kind == cppl::frontend::ProofStatementKind::Exact);
    CPPL_CHECK_EQ(result.syntax.proofs[1].statements[0].reference, std::string("a"));
    CPPL_CHECK(result.syntax.proofs[2].statements[0].kind == cppl::frontend::ProofStatementKind::Apply);
}

CPPL_TEST(the_terms_a_proof_reference_is_instantiated_at_are_delimited) {
    Recognized result;
    recognize("proof b(unsigned x)\n    proves (second(x))\n{\n    exact a(41u, add(x, 1u));\n}\n", result);

    CPPL_CHECK(!result.engine.has_errors());
    const cppl::frontend::ProofStatement& statement = result.syntax.proofs[0].statements[0];
    CPPL_CHECK(statement.kind == cppl::frontend::ProofStatementKind::Exact);
    CPPL_CHECK_EQ(statement.reference, std::string("a"));
    CPPL_CHECK_EQ(statement.arguments.size(), std::size_t{2});

    // The comma inside the nested call does not separate arguments.
    const cppl::frontend::TokenStream stream = cppl::frontend::lex(
        "proof b(unsigned x)\n    proves (second(x))\n{\n    exact a(41u, add(x, 1u));\n}\n", "main.cpp");
    CPPL_CHECK_EQ(std::string(stream.spelling(statement.arguments[0].span)), std::string("41u"));
    CPPL_CHECK_EQ(std::string(stream.spelling(statement.arguments[1].span)), std::string("add(x, 1u)"));
    CPPL_CHECK_EQ(statement.arguments[0].location.column, std::uint32_t{13});
}

CPPL_TEST(an_empty_instantiation_argument_list_names_no_terms) {
    Recognized result;
    recognize("proof b(int x)\n    proves (second(x))\n{\n    apply a();\n}\n", result);

    CPPL_CHECK(!result.engine.has_errors());
    CPPL_CHECK(result.syntax.proofs[0].statements[0].arguments.empty());
}

CPPL_TEST(a_missing_instantiation_argument_is_refused) {
    Recognized result;
    recognize("proof b(int x)\n    proves (second(x))\n{\n    exact a(1, , 2);\n}\n", result);

    CPPL_CHECK(result.engine.has_errors());
    CPPL_CHECK(result.syntax.proofs.empty());
}

CPPL_TEST(an_unbalanced_instantiation_argument_list_is_refused_not_read_as_none) {
    Recognized result;
    recognize("proof b(int x)\n    proves (second(x))\n{\n    exact a(1]);\n}\n", result);

    CPPL_CHECK(result.engine.has_errors());
    CPPL_CHECK(result.syntax.proofs.empty());
}

CPPL_TEST(a_function_returning_a_type_named_proof_is_not_a_proof) {
    Recognized result;
    recognize("proof make(int x);\nproof* holder(int x) { return nullptr; }\n", result);

    CPPL_CHECK(!result.engine.has_errors());
    CPPL_CHECK(result.syntax.proofs.empty());
}

CPPL_TEST(an_unsupported_proof_statement_is_refused_rather_than_ignored) {
    Recognized result;
    recognize("proof holds(int x)\n    proves (identity_law(x))\n{\n    have y : x == x;\n}\n", result);

    CPPL_CHECK(result.engine.has_errors());
    CPPL_CHECK(result.syntax.proofs.empty());
}

CPPL_TEST(an_assumed_premise_is_recognized_with_the_proposition_it_names) {
    Recognized result;
    recognize("proof holds(int x)\n    proves (conditional_law(x))\n"
              "{\n    assume h : identity(x) == x;\n    exact h;\n}\n",
              result);

    CPPL_CHECK(!result.engine.has_errors());
    CPPL_CHECK_EQ(result.syntax.proofs.size(), std::size_t{1});
    CPPL_CHECK_EQ(result.syntax.proofs[0].statements.size(), std::size_t{2});

    const cppl::frontend::ProofStatement& assumed = result.syntax.proofs[0].statements[0];
    CPPL_CHECK(assumed.kind == cppl::frontend::ProofStatementKind::Assume);
    CPPL_CHECK_EQ(assumed.reference, std::string("h"));

    const cppl::frontend::TokenStream stream =
        cppl::frontend::lex("proof holds(int x)\n    proves (conditional_law(x))\n"
                            "{\n    assume h : identity(x) == x;\n    exact h;\n}\n",
                            "main.cpp");
    CPPL_CHECK_EQ(std::string(stream.spelling(assumed.proposition)), std::string("identity(x) == x"));
    CPPL_CHECK(result.syntax.proofs[0].statements[1].kind == cppl::frontend::ProofStatementKind::Exact);
}

CPPL_TEST(an_assume_without_a_proposition_is_refused) {
    Recognized result;
    recognize("proof holds(int x)\n    proves (l(x))\n{\n    assume h : ;\n}\n", result);

    CPPL_CHECK(result.engine.has_errors());
    CPPL_CHECK(result.syntax.proofs.empty());
}

CPPL_TEST(a_rewrite_statement_names_the_equality_it_transforms_the_goal_with) {
    Recognized result;
    recognize("proof holds(unsigned x)\n    proves (l(x))\n"
              "{\n    assume h : x == 0u;\n    rewrite h;\n"
              "    rewrite other_holds(x);\n    refl;\n}\n",
              result);

    CPPL_CHECK(!result.engine.has_errors());
    CPPL_CHECK_EQ(result.syntax.proofs[0].statements.size(), std::size_t{4});

    const cppl::frontend::ProofStatement& named = result.syntax.proofs[0].statements[1];
    CPPL_CHECK(named.kind == cppl::frontend::ProofStatementKind::Rewrite);
    CPPL_CHECK_EQ(named.reference, std::string("h"));
    CPPL_CHECK(named.arguments.empty());

    // A rewrite may instantiate the evidence it names, like `exact` and
    // `apply`.
    const cppl::frontend::ProofStatement& instantiated = result.syntax.proofs[0].statements[2];
    CPPL_CHECK(instantiated.kind == cppl::frontend::ProofStatementKind::Rewrite);
    CPPL_CHECK_EQ(instantiated.reference, std::string("other_holds"));
    CPPL_CHECK_EQ(instantiated.arguments.size(), std::size_t{1});
}

CPPL_TEST(a_proof_body_may_carry_more_than_one_statement) {
    Recognized result;
    recognize("proof holds(unsigned x)\n    proves (l(x))\n"
              "{\n    apply conditional(x);\n    refl;\n}\n",
              result);

    CPPL_CHECK(!result.engine.has_errors());
    CPPL_CHECK_EQ(result.syntax.proofs[0].statements.size(), std::size_t{2});
    CPPL_CHECK(result.syntax.proofs[0].statements[0].kind == cppl::frontend::ProofStatementKind::Apply);
    CPPL_CHECK(result.syntax.proofs[0].statements[1].kind == cppl::frontend::ProofStatementKind::Reflexivity);
}

CPPL_TEST(an_empty_proof_body_is_refused_rather_than_treated_as_evidence) {
    Recognized result;
    recognize("proof holds(int x)\n    proves (identity_law(x))\n{\n}\n", result);

    CPPL_CHECK(result.engine.has_errors());
    CPPL_CHECK(result.syntax.proofs.empty());
}

CPPL_TEST(a_proof_inside_a_class_is_recorded_with_its_class) {
    Recognized result;
    recognize("struct S {\n    proof holds(int x)\n        proves (l(x))\n    {\n        refl;\n"
              "    }\n};\n",
              result);

    CPPL_CHECK(!result.engine.has_errors());
    CPPL_CHECK_EQ(result.syntax.proofs.size(), std::size_t{1});
    const auto& owner = result.syntax.proofs[0].owner;
    CPPL_CHECK(owner.has_value());
    CPPL_CHECK_EQ(owner->name, std::string("S"));
}

CPPL_TEST(every_proof_statement_records_where_its_keyword_was_written) {
    // The keyword alone, not the statement: it is what an editor colors.
    const std::string text =
        "proof p(E s, int a) proves (a == a) {\n"
        "    assume h : a == a;\n"
        "    rewrite h;\n"
        "    apply h;\n"
        "    exact h;\n"
        "    contradiction h;\n"
        "    induction a;\n"
        "    cases s { omit E::b by contradiction h; E::a => { refl; } }\n"
        "    decompose s { unnamed(v) => { refl; } }\n"
        "}\n"
        "verified int f(int x) ensures (result == x) { if (x != x) { contradiction p; } return x; }\n";
    Recognized result;
    recognize(text, result);
    CPPL_CHECK(!result.engine.has_errors());
    const auto spelled = [&text](const cppl::source::ByteSpan& span) {
        return text.substr(span.offset, span.length);
    };

    const auto& statements = result.syntax.proofs[0].statements;
    const std::vector<std::string> keywords = {"assume",        "rewrite",   "apply", "exact",
                                               "contradiction", "induction", "cases", "decompose"};
    CPPL_CHECK_EQ(statements.size(), keywords.size());
    for (std::size_t index = 0; index < keywords.size(); ++index) {
        CPPL_CHECK_EQ(spelled(statements[index].keyword), keywords[index]);
    }
    CPPL_CHECK_EQ(spelled(statements[6].arms[0].statements[0].keyword), std::string("contradiction"));
    CPPL_CHECK_EQ(spelled(statements[6].arms[1].statements[0].keyword), std::string("refl"));
    CPPL_CHECK_EQ(spelled(statements[7].arms[0].statements[0].keyword), std::string("refl"));

    CPPL_CHECK_EQ(result.syntax.path_contradictions.size(), std::size_t{1});
    const auto& claim = result.syntax.path_contradictions[0];
    CPPL_CHECK_EQ(spelled(claim.statement.keyword), std::string("contradiction"));
    CPPL_CHECK_EQ(claim.statement.keyword.offset, claim.span.offset);
}

CPPL_TEST(case_arms_are_nested_proof_statements_with_source_locations) {
    Recognized result;
    recognize("proof p(E s) proves (true) {\n"
              " cases s { E::a => { cases s { unnamed(v) => { refl; } } }\n"
              " unnamed(value) => { assume h : value != 0; refl; } } }",
              result);
    CPPL_CHECK(!result.engine.has_errors());
    const auto& statement = result.syntax.proofs[0].statements[0];
    CPPL_CHECK(statement.kind == cppl::frontend::ProofStatementKind::Cases);
    CPPL_CHECK_EQ(statement.arms.size(), std::size_t{2});
    CPPL_CHECK_EQ(statement.arms[0].location.line, 2u);
    CPPL_CHECK_EQ(statement.arms[1].binders[0], std::string("value"));
    // The parser classifies the label without knowing the subject: `unnamed` is
    // a name a representation reserves, `E::a` is an expression to resolve.
    CPPL_CHECK(statement.arms[1].keyword_label);
    CPPL_CHECK_EQ(statement.arms[1].spelling, std::string("unnamed"));
    CPPL_CHECK(!statement.arms[0].keyword_label);
    CPPL_CHECK_EQ(statement.arms[0].spelling, std::string("E::a"));
}

// `true` and `false` are the labels of a `bool` subject: reserved words read
// by spelling, unqualified, in a `cases` arm and in an omission (GRAMMAR.md
// 5.9, SPEC.md 20.1).
CPPL_TEST(true_and_false_are_the_labels_of_a_bool_subject) {
    Recognized result;
    recognize("proof p(bool b) proves (true) {\n"
              " cases b { false => { refl; }\n"
              " true => { refl; } }\n"
              " cases b { true => { refl; } omit false by contradiction e; } }",
              result);
    CPPL_CHECK(!result.engine.has_errors());
    const auto& split = result.syntax.proofs[0].statements[0];
    CPPL_CHECK_EQ(split.arms.size(), std::size_t{2});
    CPPL_CHECK_EQ(split.arms[0].spelling, std::string("false"));
    CPPL_CHECK_EQ(split.arms[1].spelling, std::string("true"));
    CPPL_CHECK(split.arms[0].keyword_label);
    CPPL_CHECK(split.arms[1].keyword_label);
    CPPL_CHECK_EQ(split.arms[1].location.line, 3u);
    const auto& omitting = result.syntax.proofs[0].statements[1];
    CPPL_CHECK_EQ(omitting.arms.size(), std::size_t{2});
    CPPL_CHECK(omitting.arms[1].omitted);
    CPPL_CHECK_EQ(omitting.arms[1].spelling, std::string("false"));
    CPPL_CHECK(omitting.arms[1].keyword_label);
}

// A label is an id-expression (GRAMMAR.md 5.9), so any part of it may carry
// template arguments, including a `>>` that closes two lists at once. An
// enumerator of a class template's member enumeration can be named no other way.
CPPL_TEST(case_labels_are_id_expressions_whose_parts_carry_template_arguments) {
    Recognized result;
    recognize("proof p(M s) proves (true) {\n"
              " cases s { Machine<int>::Mode::on => { refl; }\n"
              " ::Outer<Box<int>>::Mode::off => { refl; }\n"
              " omit Machine<long>::Mode::idle by contradiction e;\n"
              " alternative<1>(v) => { refl; } } }",
              result);
    CPPL_CHECK(!result.engine.has_errors());
    const auto& statement = result.syntax.proofs[0].statements[0];
    CPPL_CHECK_EQ(statement.arms.size(), std::size_t{4});
    CPPL_CHECK_EQ(statement.arms[0].spelling, std::string("Machine<int>::Mode::on"));
    CPPL_CHECK_EQ(statement.arms[1].spelling, std::string("::Outer<Box<int>>::Mode::off"));
    CPPL_CHECK(statement.arms[2].omitted);
    CPPL_CHECK_EQ(statement.arms[2].spelling, std::string("Machine<long>::Mode::idle"));
    CPPL_CHECK_EQ(statement.arms[3].spelling, std::string("alternative<1>"));
    CPPL_CHECK_EQ(statement.arms[3].binders[0], std::string("v"));
}

CPPL_TEST(cases_and_residual_names_remain_ordinary_cpp_identifiers) {
    Recognized result;
    recognize("int cases(int unnamed) { return unnamed; }\n"
              "struct induction { int valueless; };",
              result);
    CPPL_CHECK(!result.engine.has_errors());
    CPPL_CHECK(result.syntax.empty());
}

CPPL_TEST(case_nesting_is_bounded_before_recursive_projection) {
    std::string text = "proof p(E s) proves (true) {";
    for (unsigned i = 0; i < 34; ++i)
        text += " cases s { E::a => {";
    text += "refl;";
    for (unsigned i = 0; i < 34; ++i)
        text += "} }";
    text += "}";
    Recognized result;
    recognize(text, result);
    CPPL_CHECK(result.engine.has_errors());
}

// The limits docs/STATUS.md states, pinned at the boundary on both sides so
// that moving one is a deliberate change rather than a silent one.
CPPL_TEST(arms_nest_at_most_thirty_two_deep) {
    const auto nested = [](unsigned depth) {
        std::string text = "proof p(E s) proves (true) {";
        for (unsigned i = 0; i < depth; ++i) {
            text += " cases s { E::a => {";
        }
        text += " refl;";
        for (unsigned i = 0; i < depth; ++i) {
            text += " } }";
        }
        return text + " }";
    };
    Recognized deepest;
    recognize(nested(32), deepest);
    CPPL_CHECK(!deepest.engine.has_errors());

    Recognized deeper;
    recognize(nested(33), deeper);
    CPPL_CHECK(deeper.engine.has_errors());
    CPPL_CHECK(!deeper.engine.diagnostics().empty());
    CPPL_CHECK(deeper.engine.diagnostics()[0].message == "proof arms nest deeper than the supported limit");
}

CPPL_TEST(a_cases_statement_reads_at_most_sixty_four_arms_counting_omissions) {
    const auto statement = [](unsigned arms, unsigned omissions) {
        std::string text = "proof p(E s) proves (true) { cases s {";
        for (unsigned i = 0; i < arms; ++i) {
            text += " E::a" + std::to_string(i) + " => { refl; }";
        }
        for (unsigned i = 0; i < omissions; ++i) {
            text += " omit E::b" + std::to_string(i) + " by contradiction e;";
        }
        return text + " } }";
    };
    const auto arm_count_refused = [](const std::string& text) {
        Recognized result;
        recognize(text, result);
        return !result.engine.diagnostics().empty() &&
               result.engine.diagnostics()[0].message.starts_with("cases requires 1 to 64 arms");
    };
    const auto accepted = [](const std::string& text) {
        Recognized result;
        recognize(text, result);
        return !result.engine.has_errors() && result.syntax.proofs.size() == 1;
    };
    CPPL_CHECK(accepted(statement(64, 0)));
    CPPL_CHECK(arm_count_refused(statement(65, 0)));
    // An omission accounts for a case in place of an arm, so it takes an arm's
    // place in the count too.
    CPPL_CHECK(accepted(statement(63, 1)));
    CPPL_CHECK(arm_count_refused(statement(64, 1)));
}

// RFC 0024: `let` names a proposition and the evidence for it, either a
// reference instantiated at its arguments or a body of its own. The
// proposition ends at the first `=` outside brackets, so `==` stays inside it.
CPPL_TEST(a_let_statement_is_recognized_in_both_forms) {
    const std::string text = "proof b(unsigned x)\n    proves (second(x))\n{\n"
                             "    let h : f(x) == g(x, 1u) = lemma(x, 1u);\n"
                             "    let k : x == x = { let j : x == x = { refl; } exact j; }\n"
                             "    exact h;\n}\n";
    Recognized result;
    recognize(text, result);

    CPPL_CHECK(!result.engine.has_errors());
    const std::vector<cppl::frontend::ProofStatement>& statements = result.syntax.proofs[0].statements;
    CPPL_CHECK_EQ(statements.size(), std::size_t{3});
    const cppl::frontend::TokenStream stream = cppl::frontend::lex(text, "main.cpp");

    const cppl::frontend::ProofStatement& named = statements[0];
    CPPL_CHECK(named.kind == cppl::frontend::ProofStatementKind::Let);
    CPPL_CHECK_EQ(named.reference, std::string("h"));
    CPPL_CHECK_EQ(std::string(stream.spelling(named.proposition)), std::string("f(x) == g(x, 1u)"));
    CPPL_CHECK_EQ(named.evidence, std::string("lemma"));
    CPPL_CHECK_EQ(named.arguments.size(), std::size_t{2});
    CPPL_CHECK(named.body.empty());

    const cppl::frontend::ProofStatement& proven = statements[1];
    CPPL_CHECK(proven.kind == cppl::frontend::ProofStatementKind::Let);
    CPPL_CHECK(proven.evidence.empty());
    CPPL_CHECK_EQ(proven.body.size(), std::size_t{2});
    CPPL_CHECK(proven.body[0].kind == cppl::frontend::ProofStatementKind::Let);
    CPPL_CHECK_EQ(proven.body[0].body.size(), std::size_t{1});
    CPPL_CHECK(proven.body[1].kind == cppl::frontend::ProofStatementKind::Exact);
    CPPL_CHECK_EQ(std::string(stream.spelling(proven.body_span)),
                  std::string("{ let j : x == x = { refl; } exact j; }"));
}

CPPL_TEST(a_let_statement_without_its_evidence_is_refused) {
    for (const char* text : {"proof b(unsigned x)\n    proves (second(x))\n{\n    let h : x == x;\n}\n",
                             "proof b(unsigned x)\n    proves (second(x))\n{\n    let h : x == x = ;\n}\n",
                             "proof b(unsigned x)\n    proves (second(x))\n{\n    let h : = lemma;\n}\n",
                             "proof b(unsigned x)\n    proves (second(x))\n{\n    let h : x == x = lemma\n}\n"}) {
        Recognized result;
        recognize(text, result);
        CPPL_CHECK(result.engine.has_errors());
    }
}

// SPEC: PROOF-017, PROOF-018, PROOF-019. A `let` without an annotation has an empty
// proposition at its `=`: the proposition is the one the evidence establishes.
// Every right-hand side but a body is kept as written in `value`.
CPPL_TEST(a_let_is_recognized_in_each_form) {
    const std::string text = "proof b(unsigned x)\n    proves (second(x))\n{\n"
                             "    let h = ns::lemma(x, 1u);\n"
                             "    let k : f(x) == g(x, 1u) = lemma(x, 1u);\n"
                             "    let m : x == x = { let j : x == x = { refl; } exact j; }\n"
                             "    let s : @Z = @Z(x) + 1;\n"
                             "    exact h;\n}\n";
    Recognized result;
    recognize(text, result);

    CPPL_CHECK(!result.engine.has_errors());
    const std::vector<cppl::frontend::ProofStatement>& statements = result.syntax.proofs[0].statements;
    CPPL_CHECK_EQ(statements.size(), std::size_t{5});
    const auto spelled = [&text](const cppl::source::ByteSpan& span) {
        return text.substr(span.offset, span.length);
    };

    const cppl::frontend::ProofStatement& inferred = statements[0];
    CPPL_CHECK(inferred.kind == cppl::frontend::ProofStatementKind::Let);
    CPPL_CHECK_EQ(inferred.reference, std::string("h"));
    CPPL_CHECK_EQ(spelled(inferred.reference_span), std::string("h"));
    CPPL_CHECK_EQ(inferred.proposition.length, std::size_t{0});
    CPPL_CHECK_EQ(text[inferred.proposition.offset], '=');
    CPPL_CHECK_EQ(spelled(inferred.keyword), std::string("let"));
    CPPL_CHECK_EQ(spelled(inferred.span), std::string("let h = ns::lemma(x, 1u);"));
    CPPL_CHECK_EQ(inferred.location.column, std::uint32_t{5});
    CPPL_CHECK_EQ(inferred.evidence, std::string("lemma"));
    CPPL_CHECK_EQ(inferred.evidence_scope.size(), std::size_t{1});
    CPPL_CHECK_EQ(inferred.evidence_scope.front(), std::string("ns"));
    CPPL_CHECK_EQ(inferred.arguments.size(), std::size_t{2});
    CPPL_CHECK_EQ(spelled(inferred.value), std::string("ns::lemma(x, 1u)"));
    CPPL_CHECK_EQ(inferred.value_location.column, std::uint32_t{13});
    CPPL_CHECK(inferred.body.empty());

    const cppl::frontend::ProofStatement& stated = statements[1];
    CPPL_CHECK_EQ(stated.reference, std::string("k"));
    CPPL_CHECK_EQ(spelled(stated.proposition), std::string("f(x) == g(x, 1u)"));
    CPPL_CHECK_EQ(stated.evidence, std::string("lemma"));
    CPPL_CHECK_EQ(spelled(stated.value), std::string("lemma(x, 1u)"));

    const cppl::frontend::ProofStatement& proven = statements[2];
    CPPL_CHECK(proven.evidence.empty());
    CPPL_CHECK_EQ(spelled(proven.proposition), std::string("x == x"));
    CPPL_CHECK_EQ(proven.body.size(), std::size_t{2});
    CPPL_CHECK(proven.body[0].kind == cppl::frontend::ProofStatementKind::Let);
    CPPL_CHECK_EQ(spelled(proven.body_span), std::string("{ let j : x == x = { refl; } exact j; }"));
    CPPL_CHECK_EQ(proven.value.length, std::size_t{0});

    const cppl::frontend::ProofStatement& value = statements[3];
    CPPL_CHECK_EQ(value.reference, std::string("s"));
    CPPL_CHECK_EQ(spelled(value.proposition), std::string("@Z"));
    CPPL_CHECK_EQ(spelled(value.value), std::string("@Z(x) + 1"));
    CPPL_CHECK(value.evidence.empty());
    CPPL_CHECK(value.arguments.empty());
}

// SPEC: PROOF-017. The first `=` outside brackets that is no part of `<==>`
// ends the annotation, so an equivalence, a comparison and a lambda capture
// stay inside it.
CPPL_TEST(a_let_annotation_ends_at_its_equals_sign) {
    const std::string text = "proof b(unsigned x)\n    proves (second(x))\n{\n"
                             "    let e : (x > 1u) <==> (x >= 2u) = lemma(x);\n"
                             "    let s : x == (x >> 0u) = lemma(x);\n"
                             "    let l : [=] { return x == x; }() = lemma(x);\n"
                             "    let d : @Fin<x + 1> = pick((x >= 2u) <==> (x != 0u), [=] { return x; });\n"
                             "    exact e;\n}\n";
    Recognized result;
    recognize(text, result);
    CPPL_CHECK(!result.engine.has_errors());
    const auto& statements = result.syntax.proofs[0].statements;
    CPPL_CHECK_EQ(statements.size(), std::size_t{5});
    const auto spelled = [&text](const cppl::source::ByteSpan& span) {
        return text.substr(span.offset, span.length);
    };
    CPPL_CHECK_EQ(spelled(statements[0].proposition), std::string("(x > 1u) <==> (x >= 2u)"));
    CPPL_CHECK_EQ(statements[0].reference, std::string("e"));
    CPPL_CHECK_EQ(spelled(statements[1].proposition), std::string("x == (x >> 0u)"));
    CPPL_CHECK_EQ(spelled(statements[2].proposition), std::string("[=] { return x == x; }()"));
    CPPL_CHECK_EQ(spelled(statements[3].proposition), std::string("@Fin<x + 1>"));
    CPPL_CHECK_EQ(spelled(statements[3].value), std::string("pick((x >= 2u) <==> (x != 0u), [=] { return x; })"));
}

// GRAMMAR.md 3.1: a closing `>` and a following `=` are two tokens even where
// C++ lexes them as one, `>=` or `>>=`; only the `>`s of type arguments the
// annotation opened belong to it, so a comparison `>=` stays in a proposition.
CPPL_TEST(a_let_annotation_closed_by_an_angle_ends_before_the_equals_sign) {
    const std::string text = "proof b(unsigned x)\n    proves (second(x))\n{\n"
                             "    let t:@Seq<int>=s;\n"
                             "    let u : @Seq<@Seq<int>>= w;\n"
                             "    let g:@Fn<@Z,@Z>=f;\n"
                             "    let c : size(@Seq<int>{}) >= 0u = lemma(x);\n"
                             "    exact c;\n}\n";
    Recognized result;
    recognize(text, result);
    CPPL_CHECK(!result.engine.has_errors());
    const auto& statements = result.syntax.proofs[0].statements;
    CPPL_CHECK_EQ(statements.size(), std::size_t{5});
    const auto spelled = [&text](const cppl::source::ByteSpan& span) {
        return text.substr(span.offset, span.length);
    };
    CPPL_CHECK_EQ(spelled(statements[0].proposition), std::string("@Seq<int>"));
    CPPL_CHECK_EQ(spelled(statements[0].value), std::string("s"));
    CPPL_CHECK_EQ(spelled(statements[1].proposition), std::string("@Seq<@Seq<int>>"));
    CPPL_CHECK_EQ(spelled(statements[1].value), std::string("w"));
    CPPL_CHECK_EQ(spelled(statements[2].proposition), std::string("@Fn<@Z,@Z>"));
    CPPL_CHECK_EQ(statements[2].evidence, std::string("f"));
    CPPL_CHECK_EQ(spelled(statements[3].proposition), std::string("size(@Seq<int>{}) >= 0u"));
    CPPL_CHECK_EQ(statements[3].evidence, std::string("lemma"));
}

// A comparison among type arguments stands in parentheses and closes none of
// them, and the arguments of a template among them close before they do. Two
// comparisons open and close no arguments, and a `=` inside brackets ends no
// annotation. A list that its statement leaves open ends at no later `>=`.
CPPL_TEST(a_let_annotation_ends_where_its_type_arguments_do) {
    const std::string text = "proof b(unsigned x)\n    proves (second(x))\n{\n"
                             "    let i:@Fin<(x > 1u ? x : 2u)>=j;\n"
                             "    let p:@Seq<std::pair<int, @Seq<int>>>=q;\n"
                             "    let v:@Map<int, std::vector<int>>=w;\n"
                             "    let o : @Seq<int = r;\n"
                             "    let c : x >= y || x < y || y >= x = lemma(x);\n"
                             "    let d : holds(@Seq<int>= s) = lemma(x);\n"
                             "    exact c;\n}\n";
    Recognized result;
    recognize(text, result);
    CPPL_CHECK(!result.engine.has_errors());
    const auto& statements = result.syntax.proofs[0].statements;
    const std::vector<std::pair<std::string, std::string>> expected = {
        {"@Fin<(x > 1u ? x : 2u)>", "j"},          {"@Seq<std::pair<int, @Seq<int>>>", "q"},
        {"@Map<int, std::vector<int>>", "w"},      {"@Seq<int", "r"},
        {"x >= y || x < y || y >= x", "lemma(x)"}, {"holds(@Seq<int>= s)", "lemma(x)"},
    };
    CPPL_CHECK_EQ(statements.size(), expected.size() + 1);
    for (std::size_t index = 0; index < expected.size(); ++index) {
        const cppl::source::ByteSpan annotation = statements[index].proposition;
        const cppl::source::ByteSpan value = statements[index].value;
        CPPL_CHECK_EQ(text.substr(annotation.offset, annotation.length), expected[index].first);
        CPPL_CHECK_EQ(text.substr(value.offset, value.length), expected[index].second);
    }

    // `@` and the word of a type stand together.
    Recognized apart;
    recognize("proof b(unsigned x)\n    proves (second(x))\n{\n    let t : @ Seq<int>= s;\n    exact t;\n}\n", apart);
    CPPL_CHECK(apart.engine.has_errors());
}

// A `<` directly after a mathematical type word opens type arguments, so the
// commas inside them separate no instantiation arguments.
CPPL_TEST(the_commas_of_mathematical_type_arguments_separate_no_proof_arguments) {
    const std::string text = "proof b(unsigned x)\n    proves (second(x))\n{\n"
                             "    exact cancel(@Sized<@Z,n>, p, @Map<@Z, @Seq<@Z>>, (q < r), a > b);\n}\n";
    Recognized result;
    recognize(text, result);
    CPPL_CHECK(!result.engine.has_errors());
    const auto& arguments = result.syntax.proofs[0].statements[0].arguments;
    CPPL_CHECK_EQ(arguments.size(), std::size_t{5});
    const auto spelled = [&text](const cppl::source::ByteSpan& span) {
        return text.substr(span.offset, span.length);
    };
    CPPL_CHECK_EQ(spelled(arguments[0].span), std::string("@Sized<@Z,n>"));
    CPPL_CHECK_EQ(spelled(arguments[1].span), std::string("p"));
    CPPL_CHECK_EQ(spelled(arguments[2].span), std::string("@Map<@Z, @Seq<@Z>>"));
    CPPL_CHECK_EQ(spelled(arguments[3].span), std::string("(q < r)"));
    CPPL_CHECK_EQ(spelled(arguments[4].span), std::string("a > b"));
}

// SPEC: PROOF-017. A body proves a written proposition only; a `let` without
// an annotation binds evidence; every `let` has a name, an `=` and a `;`.
CPPL_TEST(a_malformed_let_is_refused_by_name) {
    const auto refused = [](const std::string& statement, const std::string& reason) {
        Recognized result;
        recognize("proof b(unsigned x)\n    proves (second(x))\n{\n    " + statement + "\n    exact h;\n}\n", result);
        bool named = false;
        for (const auto& diagnostic : result.engine.diagnostics())
            named = named || diagnostic.message.find(reason) != std::string::npos;
        return result.engine.has_errors() && named;
    };
    CPPL_CHECK(refused("let h = { refl; }", "a binding proved by a body states the proposition it proves"));
    CPPL_CHECK(refused("let h;", "'let' binds a name"));
    CPPL_CHECK(refused("let h : = lemma(x);", "'let' binds a name"));
    CPPL_CHECK(refused("let h x = lemma(x);", "'let' binds a name"));
    CPPL_CHECK(refused("let h = x + 1u;", "without an annotation is followed by its evidence"));
    CPPL_CHECK(refused("let h : x == x = ;", "is followed by its evidence, a body or a value"));
    CPPL_CHECK(refused("let h : x == x = (x;", "is followed by its evidence, a body or a value"));
    // Evidence the next statement follows misses its `;`; it is no value.
    CPPL_CHECK(refused("let h : second(x) = lemma(x)", "a proof statement ends with ';'"));
    CPPL_CHECK(refused("let h : second(x) = lemma", "a proof statement ends with ';'"));
    CPPL_CHECK(refused("let h = lemma(x)", "a proof statement ends with ';'"));
}

// SPEC: PROOF-017, WORD-002. `proof` after `const` is no proof statement: in a
// proof body `const proof h = e;` begins no statement, and outside one `proof`
// is an ordinary C++ name.
CPPL_TEST(const_proof_is_no_binding) {
    Recognized refused;
    recognize("proof b(unsigned x)\n    proves (second(x))\n{\n    const proof h = lemma(x);\n    exact h;\n}\n",
              refused);
    CPPL_CHECK(refused.engine.has_errors());
    for (const auto& diagnostic : refused.engine.diagnostics())
        CPPL_CHECK(diagnostic.message.find("binding") == std::string::npos);

    Recognized result;
    recognize("struct proof { int v; };\nconst proof made{1};\n"
              "int f(int proof) { const proof q = made; return proof + q.v; }\n",
              result);
    CPPL_CHECK(!result.engine.has_errors());
    CPPL_CHECK(result.syntax.proofs.empty());
}

// GRAMMAR.md 4. A proof states its premises in its proposition and is never
// trusted: each other form is refused by name, and no proof is recorded.
CPPL_TEST(a_proof_with_a_clause_or_qualifier_of_a_law_is_refused_by_name) {
    const auto refused = [](const std::string& text, const std::string& reason) {
        Recognized result;
        recognize(text, result);
        bool named = false;
        for (const auto& diagnostic : result.engine.diagnostics())
            named = named || diagnostic.message == reason;
        return result.engine.has_errors() && named && result.syntax.proofs.empty();
    };
    CPPL_CHECK(refused("proof p(unsigned x)\n    expects (x < 5u)\n    proves (x < 10u)\n{\n    exact h;\n}\n",
                       "a proof declaration has no 'expects' clause"));
    CPPL_CHECK(refused("trusted proof p(unsigned x)\n    proves (x + 0u == x);\n", "a proof is never trusted"));
    CPPL_CHECK(refused("trusted proof p(unsigned x)\n    proves (x + 0u == x)\n{\n    refl;\n}\n",
                       "a proof is never trusted"));
}
