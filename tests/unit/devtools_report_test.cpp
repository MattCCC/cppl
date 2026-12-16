// Trust reports as the developer tools read them (docs/TRUST.md 36): untrusted
// input, refused unless every field a tool reads is what it should be.

#include "cppl/devtools/files.hpp"
#include "cppl/devtools/report.hpp"
#include "cppl/json/json.hpp"
#include "cppl/testing/test.hpp"

#include <cstddef>
#include <string>

using namespace cppl::devtools;
using cppl::json::Value;

namespace {

const std::string kReport = R"({
  "format": "cppl-trust-report", "version": 1, "string_encoding": "percent",
  "build": {
    "compiler": "1.2.0", "source_revision": "abc", "source_tag": "none", "source_tree": "clean",
    "compiler_build": "b", "verification_semantics": "v", "verifier_semantics_digest": "d", "kernel": "k",
    "formal_core": "f", "interface_format": 4, "clang": "c", "runtime_compiler": "r", "language": "c++20",
    "target": "t", "semantic_flags": ["-std=c++20"]
  },
  "counts": {"function_contracts_proven": 1, "unresolved_obligations": 0},
  "claims": [{
    "kind": "function_contract", "subject": "kept", "symbol": null,
    "location": {"file": "a.cpp", "line": 1, "column": 14},
    "identity": "0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef",
    "status": "PROVEN", "correctness": "total", "vacuous": false, "assumption_free": true,
    "trusted_closure_empty": true, "trusted_laws": [], "unsafe_blocks": [], "library_models": [],
    "runtime_checks": [], "imported_contracts": [], "proof_dependencies": []
  }],
  "trusted_laws": [], "imported_contracts": [], "unsafe_regions": [], "runtime_validation_sites": [],
  "trusted_solvers": [], "directly_trusted_automation": [],
  "trusted_translation": {"verified": false, "components": ["clang"]},
  "implementation_binding": "unchecked", "interface_provenance": "unauthenticated",
  "unverified_ffi_boundaries": null
})";

// The report with the first `from` in it replaced.
Value edited(const std::string& from, const std::string& to) {
    std::string text = kReport;
    const std::size_t at = text.find(from);
    CPPL_CHECK(at != std::string::npos);
    text.replace(at, from.size(), to);
    return parse_document(text);
}

bool reads(const Value& report) {
    try {
        check_report(report);
    } catch (const Failure&) {
        return false;
    }
    return true;
}

bool parses(const std::string& text) {
    try {
        static_cast<void>(parse_document(text));
    } catch (const Failure&) {
        return false;
    }
    return true;
}

} // namespace

CPPL_TEST(a_report_is_read_and_summarized) {
    const Value report = parse_document(kReport);
    CPPL_CHECK(reads(report));
    const Value summary = summarize(report);
    CPPL_CHECK_EQ(summary.find("claims")->as_number(), 1.0);
    CPPL_CHECK_EQ(summary.find("proven")->as_number(), 1.0);
    CPPL_CHECK_EQ(summary.find("not_proven")->as_number(), 0.0);
    CPPL_CHECK_EQ(summary.find("assumption_free")->as_number(), 1.0);
    CPPL_CHECK(summary.find("memory_safety")->is_null());
}

CPPL_TEST(a_member_named_twice_is_refused_however_it_is_spelled) {
    CPPL_CHECK(parses(R"({"a": 1, "b": {"a": 2}})"));
    CPPL_CHECK(!parses(R"({"a": 1, "a": 2})"));
    CPPL_CHECK(!parses(R"([{"x": {"a": 1, "a": 2}}])"));
}

CPPL_TEST(a_malformed_report_is_refused) {
    CPPL_CHECK(!reads(Value(1)));
    CPPL_CHECK(!reads(edited("cppl-trust-report", "other")));
    CPPL_CHECK(!reads(edited(R"("version": 1)", R"("version": 3)")));
    CPPL_CHECK(!reads(edited(R"("version": 1)", R"("version": "1")")));
    CPPL_CHECK(!reads(edited("percent", "utf-8")));
    CPPL_CHECK(!reads(edited(R"("kernel": "k")", R"("kernel": "")")));
    CPPL_CHECK(!reads(edited(R"("unresolved_obligations": 0)", R"("unresolved_obligations": -1)")));
    CPPL_CHECK(!reads(edited(R"("unresolved_obligations": 0)", R"("unresolved_obligations": 0.5)")));
    CPPL_CHECK(!reads(edited(R"(, "unresolved_obligations": 0)", "")));
    CPPL_CHECK(!reads(edited("PROVEN", "PROVED")));
    CPPL_CHECK(!reads(edited("0123456789abcdef", "0123456789ABCDEF")));
    CPPL_CHECK(!reads(edited(R"("line": 1)", R"("line": "1")")));
    CPPL_CHECK(!reads(edited(R"("assumption_free": true)", R"("assumption_free": 1)")));
    CPPL_CHECK(!reads(edited(R"("library_models": [])", R"("library_models": [1])")));
    CPPL_CHECK(!reads(edited(R"("unsafe_regions": [], )", "")));
    CPPL_CHECK(!reads(edited(R"("components": ["clang"])", R"("components": "clang")")));
}

CPPL_TEST(a_memory_safety_claim_is_version_twos_alone) {
    const std::string claim = R"(, "memory_safety": {"claim": "none", "scope": "unit"})";
    CPPL_CHECK(!reads(edited(R"("version": 1)", R"("version": 2)")));
    CPPL_CHECK(!reads(edited(R"("version": 1)", R"("version": 1)" + claim)));
    CPPL_CHECK(reads(edited(R"("version": 1)", R"("version": 2)" + claim)));
}

CPPL_TEST(equal_reports_need_no_review) {
    const Comparison comparison = compare(parse_document(kReport), parse_document(kReport));
    CPPL_CHECK(!comparison.review_required);
    CPPL_CHECK(!comparison.build_changed);
}

CPPL_TEST(the_order_of_members_is_not_a_difference) {
    const Comparison comparison =
        compare(parse_document(kReport), edited(R"("kind": "function_contract", "subject": "kept")",
                                                R"("subject": "kept", "kind": "function_contract")"));
    CPPL_CHECK(!comparison.review_required);
}

CPPL_TEST(another_revision_of_the_compiler_is_not_a_review) {
    const Comparison comparison = compare(parse_document(kReport), edited("abc", "def"));
    CPPL_CHECK(!comparison.review_required);
    CPPL_CHECK(comparison.build_changed);
}

CPPL_TEST(a_changed_claim_boundary_count_or_flag_needs_a_review) {
    const Value before = parse_document(kReport);
    CPPL_CHECK(compare(before, edited(R"("line": 1)", R"("line": 2)")).review_required);
    CPPL_CHECK(
        compare(before, edited(R"("unsafe_regions": [])", R"("unsafe_regions": [{"line": 1}])")).review_required);
    CPPL_CHECK(
        compare(before, edited(R"("unresolved_obligations": 0)", R"("unresolved_obligations": 1)")).review_required);
    CPPL_CHECK(compare(before, edited("-std=c++20", "-std=c++23")).review_required);
}

CPPL_TEST(a_second_copy_of_a_record_is_a_difference) {
    const Value once = edited(R"("trusted_solvers": [])", R"("trusted_solvers": [{"name": "s"}])");
    const Value twice = edited(R"("trusted_solvers": [])", R"("trusted_solvers": [{"name": "s"}, {"name": "s"}])");
    const Comparison comparison = compare(once, twice);
    CPPL_CHECK(comparison.review_required);
    const Value* solvers = comparison.details.find("boundaries")->find("trusted_solvers");
    CPPL_CHECK_EQ(solvers->find("added")->as_array().size(), 1u);
    CPPL_CHECK_EQ(solvers->find("removed")->as_array().size(), 0u);
}

CPPL_TEST(a_badge_draws_counts_and_no_text_of_the_report) {
    const std::string drawn = badge(edited(R"("subject": "kept")", R"("subject": "<script>")"));
    CPPL_CHECK(drawn.contains("1 proven"));
    CPPL_CHECK(drawn.contains("0 unresolved"));
    CPPL_CHECK(!drawn.contains("script"));
}

CPPL_TEST(indented_json_reads_back_as_the_same_value) {
    const Value value = parse_document(R"({"a": [], "b": {}, "c": [1, {"d": "x\ny"}], "e": null})");
    CPPL_CHECK_EQ(parse_document(indented(value)).dump(), value.dump());
    CPPL_CHECK_EQ(indented(parse_document(R"({"a": [1, 2]})")), "{\n  \"a\": [\n    1,\n    2\n  ]\n}");
}
