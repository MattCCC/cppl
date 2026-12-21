// What a lint run judges and what it says it did not: a rule that does not
// run is listed in Outcome::not_checked, and its findings are not reported, so
// a rule that was not run is never taken for one that ran and found nothing.
// A run over some sources leaves out what only the whole project shows, and a
// run without trust reports, such as over an editor's compile, what only a
// report shows.

#include "cppl/devtools/lint.hpp"
#include "cppl/testing/test.hpp"
#include "lint_test_support.hpp"

#include <algorithm>
#include <cstddef>
#include <string>
#include <vector>

using namespace cppl::devtools::lint;
using namespace lint_test_detail;

namespace {

// A unit that verifies, with a report naming a claim proven under a trusted
// Law, a claim resting on an unsafe block, a trusted Law nothing uses and a
// Law nothing uses: one finding for each rule that reads a report.
Unit with_report() {
    return reported(results("", "", ""),
                    report(proven("law", "bound_again", 20, premise("sensor_identity", 3)) + "," +
                               proven("contract", "clamped", 30, "",
                                      R"({"location": )" + located("/project/src/a.cpp", 32) + R"(, "direct": true})") +
                               "," + proven("law", "lonely", 40),
                           trusted_law("sensor_identity", "proposition", true, 3) + "," +
                               trusted_law("never_used", "proposition", false, 4)));
}

std::vector<std::string> marked(bool Rule::* flag) {
    std::vector<std::string> out;
    for (const Rule& rule : rules()) {
        if (rule.*flag) {
            out.emplace_back(rule.id);
        }
    }
    return out;
}

const std::vector<std::string> kReportRules{"cppl.claim.rests-on-trusted", "cppl.claim.rests-on-unsafe",
                                            "cppl.trust.unused", "cppl.law.unused", "cppl.proof.unused"};
const std::vector<std::string> kProjectRules{"cppl.law.unused", "cppl.proof.unused", "cppl.lint.suppression-unused"};

bool reports(const Outcome& outcome, const std::string& rule) {
    return std::ranges::any_of(outcome.findings, [&rule](const Finding& finding) { return finding.rule == rule; });
}

} // namespace

CPPL_TEST(the_rules_that_read_a_trust_report_are_marked) {
    CPPL_CHECK_EQ(marked(&Rule::report), kReportRules);
    CPPL_CHECK_EQ(marked(&Rule::project), kProjectRules);
}

CPPL_TEST(a_run_over_the_project_with_its_reports_judges_every_rule) {
    const Outcome outcome = run({with_report()});
    CPPL_CHECK(outcome.not_checked.empty());
    // Each rule that reads a report found what the report holds.
    for (const std::string& rule :
         {std::string("cppl.claim.rests-on-trusted"), std::string("cppl.claim.rests-on-unsafe"),
          std::string("cppl.trust.unused"), std::string("cppl.law.unused")}) {
        CPPL_CHECK(reports(outcome, rule));
    }
}

CPPL_TEST(a_run_over_some_sources_names_the_rules_only_the_project_shows) {
    const Outcome outcome =
        lint::lint(std::vector<Unit>{with_report()}, {}, kRoot, {.scope = Scope::Sources, .reader = from_files});
    CPPL_CHECK_EQ(outcome.not_checked, kProjectRules);
    CPPL_CHECK(!reports(outcome, "cppl.law.unused"));
    CPPL_CHECK(reports(outcome, "cppl.claim.rests-on-trusted"));
}

CPPL_TEST(a_run_without_trust_reports_judges_no_rule_that_reads_one) {
    // A report given all the same is not read: the run says it has none.
    const Outcome outcome =
        lint::lint(std::vector<Unit>{with_report()}, {}, kRoot, {.trust_reports = false, .reader = from_files});
    CPPL_CHECK_EQ(outcome.not_checked, kReportRules);
    for (const std::string& rule : kReportRules) {
        CPPL_CHECK(!reports(outcome, rule));
    }
    CPPL_CHECK_EQ(outcome.notes, std::size_t{0});
    CPPL_CHECK_EQ(outcome.warnings, std::size_t{0});
    // What the results document records is still judged.
    const Outcome results_only =
        lint::lint(std::vector<Unit>{unit(results("", claim("contract", "f", "TRUSTED", 5), ""))}, {}, kRoot,
                   {.trust_reports = false, .reader = from_files});
    CPPL_CHECK(reports(results_only, "cppl.claim.trusted"));
}

CPPL_TEST(an_editor_run_leaves_out_both_kinds_once_each_in_rule_order) {
    const Outcome outcome = lint::lint(std::vector<Unit>{with_report()}, {}, kRoot,
                                       {.scope = Scope::Sources, .trust_reports = false, .reader = from_files});
    std::vector<std::string> expected;
    for (const Rule& rule : rules()) {
        if (rule.project || rule.report) {
            expected.emplace_back(rule.id);
        }
    }
    CPPL_CHECK_EQ(outcome.not_checked, expected);
    CPPL_CHECK_EQ(outcome.not_checked.size(), std::size_t{6});
}
