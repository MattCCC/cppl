// Case-site lookup, missing-case completion and hover over the states the
// compiler's case engine recorded.
//
// These drive the view directly with a hand-built syntax tree and a hand-built
// record, so they check the view's own logic -- which site encloses an offset,
// which states are still unwritten, how a state is presented -- without
// depending on Clang being present. `lsp_fixtures_test` covers the real
// pipeline end to end.

#include "cppl/elaboration/elaborate.hpp"
#include "cppl/frontend/syntax.hpp"
#include "cppl/lsp/decomposition_view.hpp"
#include "cppl/lsp/protocol.hpp"
#include "cppl/source/location.hpp"
#include "cppl/testing/test.hpp"

#include <cstddef>
#include <cstdint>
#include <optional>
#include <string>
#include <utility>
#include <vector>

using namespace cppl::lsp;
using cppl::elaboration::SubjectStates;
using cppl::frontend::ProofArm;
using cppl::frontend::ProofDeclaration;
using cppl::frontend::ProofStatement;
using cppl::frontend::ProofStatementKind;
using cppl::frontend::Syntax;

namespace {

cppl::source::SourceLocation location_at(std::uint32_t line) {
    return {"proof.cpp", line, 5};
}

// `cases v { ... }` whose arm block spans [offset, offset + length).
ProofStatement cases_statement(std::size_t offset, std::size_t length, std::uint32_t line,
                               const std::vector<std::string>& written_labels) {
    ProofStatement statement;
    statement.kind = ProofStatementKind::Cases;
    statement.reference = "v";
    statement.location = location_at(line);
    statement.arms_span = {offset, length};
    for (const std::string& label : written_labels) {
        ProofArm arm;
        arm.spelling = label;
        arm.location = location_at(line);
        statement.arms.push_back(std::move(arm));
    }
    return statement;
}

// The three states of a two-alternative variant: the named alternatives plus
// the residual `valueless` the engine derives.
SubjectStates variant_record(std::uint32_t line) {
    SubjectStates record;
    record.location = location_at(line);
    record.subject = "v";
    record.representation = "std::variant<int, bool>";
    record.provider = "resolved structural values";
    record.states.push_back({"alternative<0>", {"value"}, false});
    record.states.push_back({"alternative<1>", {"value"}, false});
    record.states.push_back({"valueless", {}, true});
    return record;
}

Syntax syntax_with(std::vector<ProofStatement> statements) {
    ProofDeclaration proof;
    proof.name = "p";
    proof.statements = std::move(statements);
    Syntax syntax;
    syntax.proofs.push_back(std::move(proof));
    return syntax;
}

} // namespace

CPPL_TEST(case_site_found_inside_arm_block) {
    const Syntax syntax = syntax_with({cases_statement(100, 50, 7, {})});
    const std::vector<SubjectStates> recorded{variant_record(7)};

    CPPL_CHECK(enclosing_case_site(syntax, recorded, 120).has_value());
    // Both braces count as inside: completing right after typing '{' is the
    // common case.
    CPPL_CHECK(enclosing_case_site(syntax, recorded, 100).has_value());
    CPPL_CHECK(enclosing_case_site(syntax, recorded, 150).has_value());
}

CPPL_TEST(case_site_absent_outside_arm_block) {
    const Syntax syntax = syntax_with({cases_statement(100, 50, 7, {})});
    const std::vector<SubjectStates> recorded{variant_record(7)};

    CPPL_CHECK(!enclosing_case_site(syntax, recorded, 99).has_value());
    CPPL_CHECK(!enclosing_case_site(syntax, recorded, 151).has_value());
}

CPPL_TEST(case_site_resolves_innermost_when_nested) {
    // An outer `cases` spanning [100, 200) whose arm holds an inner one
    // spanning [130, 160). An offset in the inner block belongs to the inner
    // site: that is the block the author is completing in.
    ProofStatement outer = cases_statement(100, 100, 7, {});
    ProofArm arm;
    arm.spelling = "alternative<0>";
    arm.location = location_at(8);
    arm.statements.push_back(cases_statement(130, 30, 9, {}));
    outer.arms.push_back(std::move(arm));

    const Syntax syntax = syntax_with({std::move(outer)});
    std::vector<SubjectStates> recorded{variant_record(7), variant_record(9)};
    recorded[1].subject = "inner";

    const auto inner_site = enclosing_case_site(syntax, recorded, 140);
    CPPL_CHECK(inner_site.has_value());
    CPPL_CHECK(inner_site->states != nullptr);
    CPPL_CHECK(inner_site->states->subject == "inner");

    const auto outer_site = enclosing_case_site(syntax, recorded, 110);
    CPPL_CHECK(outer_site.has_value());
    CPPL_CHECK(outer_site->states != nullptr);
    CPPL_CHECK(outer_site->states->subject == "v");
}

// SPEC: CASE-017
// A split in a verified body is a case site like one in a proof body, read from
// the states the compiler recorded while elaborating the body, and the
// innermost split around the cursor wins.
CPPL_TEST(case_site_found_in_a_split_on_a_runtime_path) {
    ProofStatement outer = cases_statement(300, 100, 12, {"alternative<0>"});
    outer.arms.front().statements.push_back(cases_statement(320, 30, 13, {}));
    cppl::frontend::PathCaseSplit split;
    split.statement = std::move(outer);
    Syntax syntax;
    syntax.path_splits.push_back(std::move(split));
    std::vector<SubjectStates> recorded{variant_record(12), variant_record(13)};
    recorded[1].subject = "inner";

    const auto outer_site = enclosing_case_site(syntax, recorded, 310);
    CPPL_CHECK(outer_site.has_value());
    CPPL_CHECK(outer_site->states != nullptr);
    CPPL_CHECK(outer_site->states->subject == "v");
    const auto inner_site = enclosing_case_site(syntax, recorded, 330);
    CPPL_CHECK(inner_site.has_value());
    CPPL_CHECK(inner_site->states != nullptr);
    CPPL_CHECK(inner_site->states->subject == "inner");
    CPPL_CHECK(!enclosing_case_site(syntax, recorded, 401).has_value());

    // The arm already written is not offered again.
    const auto items = missing_case_completions(*outer_site);
    CPPL_CHECK_EQ(items.size(), std::size_t{2});
}

CPPL_TEST(completion_offers_every_unwritten_state) {
    const Syntax syntax = syntax_with({cases_statement(100, 50, 7, {})});
    const std::vector<SubjectStates> recorded{variant_record(7)};
    const auto site = enclosing_case_site(syntax, recorded, 120);
    CPPL_CHECK(site.has_value());

    const std::vector<CompletionItem> items = missing_case_completions(*site);
    CPPL_CHECK(items.size() == 3);
    CPPL_CHECK(items[0].label == "alternative<0>");
    CPPL_CHECK(items[1].label == "alternative<1>");
    CPPL_CHECK(items[2].label == "valueless");
    // The provider's order is preserved, so the editor does not reorder the
    // partition into something arbitrary.
    CPPL_CHECK(items[0].sortText < items[1].sortText);
    CPPL_CHECK(items[1].sortText < items[2].sortText);
}

CPPL_TEST(completion_omits_states_already_written) {
    const Syntax syntax = syntax_with({cases_statement(100, 50, 7, {"alternative<0>", "valueless"})});
    const std::vector<SubjectStates> recorded{variant_record(7)};
    const auto site = enclosing_case_site(syntax, recorded, 120);
    CPPL_CHECK(site.has_value());

    const std::vector<CompletionItem> items = missing_case_completions(*site);
    CPPL_CHECK(items.size() == 1);
    CPPL_CHECK(items[0].label == "alternative<1>");
}

CPPL_TEST(completion_inserts_arm_with_provider_binders) {
    const Syntax syntax = syntax_with({cases_statement(100, 50, 7, {})});
    const std::vector<SubjectStates> recorded{variant_record(7)};
    const auto site = enclosing_case_site(syntax, recorded, 120);
    CPPL_CHECK(site.has_value());

    const std::vector<CompletionItem> items = missing_case_completions(*site);
    CPPL_CHECK(items.size() == 3);
    // A payload state inserts its binder; the residual carries none here, so
    // it inserts no binder list rather than an empty one.
    CPPL_CHECK(items[0].insertText.starts_with("alternative<0>(value) => {"));
    CPPL_CHECK(items[2].insertText.starts_with("valueless => {"));
}

CPPL_TEST(completion_is_empty_without_a_compiler_record) {
    // No record for this statement: the pipeline never reached elaboration,
    // or no provider models the subject. Offering nothing is the whole point
    // -- the server must not invent states the compiler did not confirm.
    const Syntax syntax = syntax_with({cases_statement(100, 50, 7, {})});
    const std::vector<SubjectStates> none;
    const auto site = enclosing_case_site(syntax, none, 120);
    CPPL_CHECK(site.has_value());
    CPPL_CHECK(site->states == nullptr);
    CPPL_CHECK(missing_case_completions(*site).empty());
    CPPL_CHECK(!case_site_hover(*site).has_value());
}

CPPL_TEST(hover_marks_written_and_residual_states) {
    const Syntax syntax = syntax_with({cases_statement(100, 50, 7, {"alternative<0>"})});
    const std::vector<SubjectStates> recorded{variant_record(7)};
    const auto site = enclosing_case_site(syntax, recorded, 120);
    CPPL_CHECK(site.has_value());

    const std::optional<Hover> hover = case_site_hover(*site);
    CPPL_CHECK(hover.has_value());
    CPPL_CHECK(hover->contents.find("std::variant<int, bool>") != std::string::npos);
    // The written arm is checked off and the unwritten ones are not, so the
    // author can see what is still owed.
    CPPL_CHECK(hover->contents.find("- [x] `alternative<0>(value)`") != std::string::npos);
    CPPL_CHECK(hover->contents.find("- [ ] `alternative<1>(value)`") != std::string::npos);
    CPPL_CHECK(hover->contents.find("- [ ] `valueless` — residual") != std::string::npos);
}

// SPEC: CASE-004
CPPL_TEST(omitted_state_is_accounted_for_but_not_presented_as_an_arm) {
    // `omit valueless by contradiction e;` accounts for the state (CASE-004),
    // so completion must not offer it again. It is accounted for by a claim
    // that the state cannot occur, not by an arm, and the hover says so. The
    // hover is built from syntax alone, so it must not present that claim as
    // checked: an omission whose evidence fails hovers exactly the same way.
    ProofStatement statement = cases_statement(100, 50, 7, {"alternative<0>"});
    ProofArm omission;
    omission.spelling = "valueless";
    omission.location = location_at(7);
    omission.omitted = true;
    statement.arms.push_back(std::move(omission));
    const Syntax syntax = syntax_with({std::move(statement)});
    const std::vector<SubjectStates> recorded{variant_record(7)};
    const auto site = enclosing_case_site(syntax, recorded, 120);
    CPPL_CHECK(site.has_value());

    const std::vector<CompletionItem> items = missing_case_completions(*site);
    CPPL_CHECK(items.size() == 1);
    CPPL_CHECK(items[0].label == "alternative<1>");

    const std::optional<Hover> hover = case_site_hover(*site);
    CPPL_CHECK(hover.has_value());
    CPPL_CHECK(hover->contents.find("- [x] `valueless` — residual — omitted, claimed impossible by contradiction") !=
               std::string::npos);
    CPPL_CHECK(hover->contents.find("shown") == std::string::npos);
    CPPL_CHECK(hover->contents.find("proven") == std::string::npos);
    // An ordinary arm is not described as omitted.
    CPPL_CHECK(hover->contents.find("`alternative<0>(value)` — omitted") == std::string::npos);
}

CPPL_TEST(product_hover_names_components_not_alternatives) {
    // A product is not a sum. Its one `components(...)` arm must not be
    // presented as a state partition (`AGENTS.md` 39).
    SubjectStates record;
    record.location = location_at(7);
    record.subject = "p";
    record.representation = "std::pair<int, bool>";
    record.provider = "resolved structural values";
    record.product = true;
    record.states.push_back({"components", {"first", "second"}, false});

    ProofStatement statement = cases_statement(100, 50, 7, {});
    statement.kind = ProofStatementKind::Decompose;
    const Syntax syntax = syntax_with({std::move(statement)});
    const std::vector<SubjectStates> recorded{record};
    const auto site = enclosing_case_site(syntax, recorded, 120);
    CPPL_CHECK(site.has_value());

    const std::optional<Hover> hover = case_site_hover(*site);
    CPPL_CHECK(hover.has_value());
    CPPL_CHECK(hover->contents.find("Product decomposition") != std::string::npos);
    CPPL_CHECK(hover->contents.find("components(first, second)") != std::string::npos);
    CPPL_CHECK(hover->contents.find("residual") == std::string::npos);
}

// SPEC: INDUCT-003
CPPL_TEST(induction_site_offers_the_principles_cases) {
    // `induction n { zero => { ... } }`: the principle's other case is still
    // owed, and both come from the compiler's record, never from the editor.
    SubjectStates record;
    record.location = location_at(7);
    record.subject = "n";
    record.representation = "unsigned int";
    record.provider = "the unsigned induction principle";
    record.induction = true;
    record.states.push_back({"zero", {}, false});
    record.states.push_back({"successor", {"pred"}, false});

    ProofStatement statement = cases_statement(100, 50, 7, {"zero"});
    statement.kind = ProofStatementKind::Induction;
    const Syntax syntax = syntax_with({std::move(statement)});
    const std::vector<SubjectStates> recorded{record};
    const auto site = enclosing_case_site(syntax, recorded, 120);
    CPPL_CHECK(site.has_value());

    const std::vector<CompletionItem> items = missing_case_completions(*site);
    CPPL_CHECK(items.size() == 1);
    CPPL_CHECK(items[0].label == "successor");
    CPPL_CHECK(items[0].insertText.starts_with("successor(pred) => {"));

    const std::optional<Hover> hover = case_site_hover(*site);
    CPPL_CHECK(hover.has_value());
    CPPL_CHECK(hover->contents.find("Induction, by the unsigned induction principle") != std::string::npos);
    CPPL_CHECK(hover->contents.find("- [x] `zero`") != std::string::npos);
    CPPL_CHECK(hover->contents.find("- [ ] `successor(pred)`") != std::string::npos);
    CPPL_CHECK(hover->contents.find("decomposition") == std::string::npos);

    // Without the compiler's record there is nothing to offer.
    const std::vector<SubjectStates> none;
    const auto unrecorded = enclosing_case_site(syntax, none, 120);
    CPPL_CHECK(unrecorded.has_value() && missing_case_completions(*unrecorded).empty());
}

// --- the split a code action's range overlaps -------------------------------
//
// A diagnostic about a split is reported at its keyword. These build each
// statement over real text, with its spans found in that text.

namespace {

// A `cases` statement written in `text` at `keyword`, its spans found there:
// the statement through the brace closing its arms, and one arm per label.
ProofStatement cases_in(const std::string& text, std::size_t keyword, const std::vector<std::string>& labels,
                        std::uint32_t line) {
    ProofStatement statement;
    statement.kind = ProofStatementKind::Cases;
    statement.reference = "s";
    statement.location = location_at(line);
    const std::size_t open = text.find('{', keyword);
    std::size_t close = open;
    for (std::size_t depth = 0; close < text.size(); ++close) {
        depth += text[close] == '{' ? 1U : 0U;
        depth -= text[close] == '}' ? 1U : 0U;
        if (depth == 0) {
            break;
        }
    }
    statement.arms_span = {open, close + 1 - open};
    statement.span = {keyword, close + 1 - keyword};
    for (const std::string& label : labels) {
        ProofArm arm;
        arm.spelling = label;
        arm.label = {text.find(label, open), label.size()};
        arm.location = location_at(line);
        statement.arms.push_back(std::move(arm));
    }
    return statement;
}

} // namespace

CPPL_TEST(case_action_ranges_are_half_open_and_a_cursor_must_be_inside) {
    const std::string text = "  cases s { One::one => {} }  ";
    const std::size_t start = text.find("cases");
    const std::size_t end = text.rfind('}') + 1;
    const Syntax syntax = syntax_with({cases_in(text, start, {"One::one"}, 1)});
    const std::vector<SubjectStates> recorded;
    const auto found = [&](std::size_t from, std::size_t to) {
        return case_site_overlapping(syntax, recorded, from, to).has_value();
    };
    CPPL_CHECK(!found(0, start));
    CPPL_CHECK(found(0, start + 1));
    CPPL_CHECK(found(start, start));
    CPPL_CHECK(found(end - 1, end - 1));
    CPPL_CHECK(found(end - 1, text.size()));
    CPPL_CHECK(!found(end, end));
    CPPL_CHECK(!found(end, text.size()));
    CPPL_CHECK(!found(end - 1, start + 1));
}

CPPL_TEST(the_split_is_found_from_the_keyword_a_diagnostic_points_at) {
    // `enclosing_case_site` looks inside the arm block, for completion; a
    // diagnostic about the split is at its keyword, before the block.
    const std::string text = "proof p(One s, One t)\n    proves (s == s)\n{\n"
                             "    cases s {\n"
                             "        One::one => {\n"
                             "            cases t {\n"
                             "                One::one => {\n"
                             "                }\n"
                             "            }\n"
                             "        }\n"
                             "    }\n"
                             "}\n";
    const std::size_t outer_keyword = text.find("cases s");
    const std::size_t inner_keyword = text.find("cases t");
    ProofStatement outer = cases_in(text, outer_keyword, {"One::one"}, 4);
    outer.arms.front().statements.push_back(cases_in(text, inner_keyword, {"One::one"}, 6));
    const Syntax syntax = syntax_with({std::move(outer)});
    const std::vector<SubjectStates> recorded;

    CPPL_CHECK(!enclosing_case_site(syntax, recorded, outer_keyword).has_value());
    const auto outer_site = case_site_overlapping(syntax, recorded, outer_keyword, outer_keyword + 5);
    CPPL_CHECK(outer_site.has_value());
    if (outer_site.has_value()) {
        CPPL_CHECK_EQ(outer_site->statement->location.line, std::uint32_t{4});
    }
    const auto inner_site = case_site_overlapping(syntax, recorded, inner_keyword, inner_keyword);
    CPPL_CHECK(inner_site.has_value());
    if (inner_site.has_value()) {
        CPPL_CHECK_EQ(inner_site->statement->location.line, std::uint32_t{6});
    }
    CPPL_CHECK(!case_site_overlapping(syntax, recorded, 0, 3).has_value());
}

// --- the missing-cases quick fix --------------------------------------------
//
// These apply the edit the fix returns, and compare the whole document.

namespace {

SubjectStates record_of(std::uint32_t line, std::vector<SubjectStates::State> states, bool known) {
    SubjectStates record;
    record.location = location_at(line);
    record.subject = "s";
    record.representation = "One";
    record.provider = "scoped enumeration";
    record.states = std::move(states);
    record.coverage_known = known;
    return record;
}

std::string applied(const std::string& text, const MissingCasesFix& fix) {
    return text.substr(0, fix.replaced.offset) + fix.text + text.substr(fix.replaced.end());
}

const std::string kAliased = "proof p(One s)\n"
                             "    proves (s == s)\n"
                             "{\n"
                             "    cases s {\n"
                             "        One::alias => {\n"
                             "            refl;\n"
                             "        }\n"
                             "    }\n"
                             "}\n";

} // namespace

CPPL_TEST(the_fix_adds_only_the_states_the_compiler_found_uncovered) {
    // `One::alias` is spelled differently from the state's label `One::one`,
    // and the compiler matched it to that state: only the residual is missing.
    // A comparison of spellings would add `One::one` again, which the compiler
    // refuses as a duplicate case.
    const Syntax syntax = syntax_with({cases_in(kAliased, kAliased.find("cases"), {"One::alias"}, 4)});
    const std::vector<SubjectStates> recorded{
        record_of(4, {{"One::one", {}, false, true}, {"unnamed", {"value"}, true, false}}, true)};
    const auto site = case_site_overlapping(syntax, recorded, kAliased.find("cases"), kAliased.find("cases"));
    CPPL_CHECK(site.has_value());
    const std::optional<MissingCasesFix> fix = missing_cases_fix(*site, kAliased);
    CPPL_CHECK(fix.has_value());
    if (fix.has_value()) {
        CPPL_CHECK_EQ(fix->title, std::string("Add the missing case 'unnamed'"));
        CPPL_CHECK_EQ(applied(kAliased, *fix), std::string("proof p(One s)\n"
                                                           "    proves (s == s)\n"
                                                           "{\n"
                                                           "    cases s {\n"
                                                           "        One::alias => {\n"
                                                           "            refl;\n"
                                                           "        }\n"
                                                           "\n"
                                                           "        unnamed(value) => {\n"
                                                           "        }\n"
                                                           "    }\n"
                                                           "}\n"));
    }
}

CPPL_TEST(the_fix_puts_the_arms_of_a_split_written_on_one_line_on_lines_of_their_own) {
    // Missing states come in the provider's order, the residual last.
    const std::string text = "proof p(Mode s)\n    proves (s == s)\n{\n    cases s { Mode::idle => { refl; } }\n}\n";
    const Syntax syntax = syntax_with({cases_in(text, text.find("cases"), {"Mode::idle"}, 4)});
    const std::vector<SubjectStates> recorded{record_of(
        4, {{"Mode::idle", {}, false, true}, {"Mode::busy", {}, false, false}, {"unnamed", {"value"}, true, false}},
        true)};
    const auto site = case_site_overlapping(syntax, recorded, text.find("cases"), text.find("cases"));
    CPPL_CHECK(site.has_value());
    const std::optional<MissingCasesFix> fix = missing_cases_fix(*site, text);
    CPPL_CHECK(fix.has_value());
    if (fix.has_value()) {
        CPPL_CHECK_EQ(fix->title, std::string("Add the 2 missing cases"));
        CPPL_CHECK_EQ(applied(text, *fix), std::string("proof p(Mode s)\n    proves (s == s)\n{\n"
                                                       "    cases s { Mode::idle => { refl; }\n"
                                                       "        Mode::busy => {\n"
                                                       "        }\n"
                                                       "\n"
                                                       "        unnamed(value) => {\n"
                                                       "        }\n"
                                                       "    }\n"
                                                       "}\n"));
    }

    // A split with no arms is refused before the engine records coverage, so
    // a record that says otherwise is not taken at its word.
    const std::string bare = "proof p(Mode s)\n    proves (s == s)\n{\n    cases s {}\n}\n";
    const Syntax bare_syntax = syntax_with({cases_in(bare, bare.find("cases"), {}, 4)});
    const auto bare_site = case_site_overlapping(bare_syntax, recorded, bare.find("cases"), bare.find("cases"));
    CPPL_CHECK(bare_site.has_value());
    if (bare_site.has_value()) {
        CPPL_CHECK(!missing_cases_fix(*bare_site, bare).has_value());
    }
}

CPPL_TEST(there_is_no_fix_without_the_compilers_coverage) {
    const Syntax syntax = syntax_with({cases_in(kAliased, kAliased.find("cases"), {"One::alias"}, 4)});
    const std::size_t keyword = kAliased.find("cases");

    // The compiler stopped before matching every arm: nothing says which
    // states are covered, so nothing is offered, however the record reads.
    const std::vector<SubjectStates> unknown{
        record_of(4, {{"One::one", {}, false, false}, {"unnamed", {"value"}, true, false}}, false)};
    const auto unknown_site = case_site_overlapping(syntax, unknown, keyword, keyword);
    CPPL_CHECK(unknown_site.has_value());
    if (unknown_site.has_value()) {
        CPPL_CHECK(!missing_cases_fix(*unknown_site, kAliased).has_value());
    }

    // Every state covered: nothing is missing.
    const std::vector<SubjectStates> covered{
        record_of(4, {{"One::one", {}, false, true}, {"unnamed", {"value"}, true, true}}, true)};
    const auto covered_site = case_site_overlapping(syntax, covered, keyword, keyword);
    CPPL_CHECK(covered_site.has_value());
    if (covered_site.has_value()) {
        CPPL_CHECK(!missing_cases_fix(*covered_site, kAliased).has_value());
    }

    // No record at all.
    const std::vector<SubjectStates> none;
    const auto bare_site = case_site_overlapping(syntax, none, keyword, keyword);
    CPPL_CHECK(bare_site.has_value());
    if (bare_site.has_value()) {
        CPPL_CHECK(!missing_cases_fix(*bare_site, kAliased).has_value());
    }

    // Text that no longer has the arm block where the statement says it is.
    const std::vector<SubjectStates> recorded{
        record_of(4, {{"One::one", {}, false, true}, {"unnamed", {"value"}, true, false}}, true)};
    const auto site = case_site_overlapping(syntax, recorded, keyword, keyword);
    CPPL_CHECK(site.has_value());
    if (site.has_value()) {
        CPPL_CHECK(!missing_cases_fix(*site, "proof p(One s)\n").has_value());
    }
}

CPPL_TEST(the_fix_follows_the_indentation_of_the_written_arms) {
    // Two spaces a level: the new arm lines up with the written one, not with
    // a default four spaces in from the statement.
    const std::string text = "proof p(Mode s)\n  proves (s == s)\n{\n"
                             "  cases s {\n"
                             "    Mode::idle => {\n"
                             "      refl;\n"
                             "    }\n"
                             "  }\n"
                             "}\n";
    const Syntax syntax = syntax_with({cases_in(text, text.find("cases"), {"Mode::idle"}, 4)});
    const std::vector<SubjectStates> recorded{
        record_of(4, {{"Mode::idle", {}, false, true}, {"Mode::busy", {}, false, false}}, true)};
    const auto site = case_site_overlapping(syntax, recorded, text.find("cases"), text.find("cases"));
    CPPL_CHECK(site.has_value());
    const std::optional<MissingCasesFix> fix = missing_cases_fix(*site, text);
    CPPL_CHECK(fix.has_value());
    if (fix.has_value()) {
        CPPL_CHECK_EQ(applied(text, *fix), std::string("proof p(Mode s)\n  proves (s == s)\n{\n"
                                                       "  cases s {\n"
                                                       "    Mode::idle => {\n"
                                                       "      refl;\n"
                                                       "    }\n"
                                                       "\n"
                                                       "    Mode::busy => {\n"
                                                       "    }\n"
                                                       "  }\n"
                                                       "}\n"));
    }
}

// --- completion and hover over an arm spelled with an alias -----------------

CPPL_TEST(completion_and_hover_count_the_arm_the_compiler_matched_to_a_state) {
    // The compiler matched `One::alias` to the state `One::one`. Completion does
    // not offer that state again, which the compiler would refuse as a
    // duplicate case, and the hover checks it off, naming the arm.
    const Syntax syntax = syntax_with({cases_in(kAliased, kAliased.find("cases"), {"One::alias"}, 4)});
    SubjectStates::State one{"One::one", {}, false, true};
    one.covered_by = "One::alias";
    const std::vector<SubjectStates> recorded{record_of(4, {one, {"unnamed", {"value"}, true, false}}, true)};
    const auto site = enclosing_case_site(syntax, recorded, kAliased.find("One::alias"));
    CPPL_CHECK(site.has_value());
    if (!site.has_value()) {
        return;
    }
    const std::vector<CompletionItem> items = missing_case_completions(*site);
    CPPL_CHECK_EQ(items.size(), std::size_t{1});
    if (items.size() == 1) {
        CPPL_CHECK_EQ(items.front().label, std::string("unnamed"));
    }
    const std::optional<Hover> hover = case_site_hover(*site);
    CPPL_CHECK(hover.has_value());
    if (hover.has_value()) {
        CPPL_CHECK(hover->contents.contains("- [x] `One::one` — written as `One::alias`\n"));
        CPPL_CHECK(hover->contents.contains("- [ ] `unnamed(value)` — residual\n"));
    }
}

CPPL_TEST(an_arm_the_record_names_counts_only_while_it_is_written) {
    // The record is a compile behind the text: the alias arm it names has since
    // been deleted, so the state it covered is offered again.
    const Syntax syntax = syntax_with({cases_in(kAliased, kAliased.find("cases"), {"One::other"}, 4)});
    SubjectStates::State one{"One::one", {}, false, true};
    one.covered_by = "One::alias";
    const std::vector<SubjectStates> recorded{record_of(4, {one, {"unnamed", {"value"}, true, false}}, true)};
    const auto site = enclosing_case_site(syntax, recorded, kAliased.find("One::alias"));
    CPPL_CHECK(site.has_value());
    if (!site.has_value()) {
        return;
    }
    CPPL_CHECK_EQ(missing_case_completions(*site).size(), std::size_t{2});
    const std::optional<Hover> hover = case_site_hover(*site);
    CPPL_CHECK(hover.has_value() && hover->contents.contains("- [ ] `One::one`\n"));
}

CPPL_TEST(an_arm_is_matched_by_spelling_alone_without_the_compilers_coverage) {
    // The compiler stopped before matching every arm: what the record says
    // covers a state is not used, and only an arm spelled as a label counts.
    const Syntax syntax = syntax_with({cases_in(kAliased, kAliased.find("cases"), {"One::alias"}, 4)});
    SubjectStates::State one{"One::one", {}, false, true};
    one.covered_by = "One::alias";
    const std::vector<SubjectStates> recorded{record_of(4, {one, {"unnamed", {"value"}, true, false}}, false)};
    const auto site = enclosing_case_site(syntax, recorded, kAliased.find("One::alias"));
    CPPL_CHECK(site.has_value());
    if (site.has_value()) {
        CPPL_CHECK_EQ(missing_case_completions(*site).size(), std::size_t{2});
    }
}
