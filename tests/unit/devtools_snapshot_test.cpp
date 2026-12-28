// Snapshots: the trust reports of several units in one file, refused when a
// report in it is not the one it was written with.

#include "cppl/devtools/files.hpp"
#include "cppl/devtools/snapshot.hpp"
#include "cppl/devtools/temporary_directory.hpp"
#include "cppl/json/json.hpp"
#include "cppl/testing/test.hpp"

#include <cstddef>
#include <filesystem>
#include <string>

using namespace cppl::devtools;
using cppl::json::Value;

namespace fs = std::filesystem;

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

std::string replaced(std::string text, const std::string& from, const std::string& to) {
    const std::size_t at = text.find(from);
    CPPL_CHECK(at != std::string::npos);
    return text.replace(at, from.size(), to);
}

template <typename Action> bool fails(Action action) {
    try {
        action();
    } catch (const Failure&) {
        return true;
    }
    return false;
}

// A directory with two reports and, on request, a manifest over them.
struct Project {
    TemporaryDirectory directory;

    Project() {
        write_new(file("one.json"), kReport);
        write_new(file("two.json"), replaced(kReport, R"("line": 1)", R"("line": 2)"));
        write_new(file("open.json"),
                  replaced(kReport, R"("unresolved_obligations": 0)", R"("unresolved_obligations": 1)"));
    }
    [[nodiscard]] fs::path file(const std::string& name) const {
        return directory.path() / name;
    }
    [[nodiscard]] std::string unit(const std::string& id, const std::string& report) const {
        return R"({"id":")" + id + R"(","path":")" + file(report).string() + R"("})";
    }
    [[nodiscard]] Value capture(const std::string& units) const {
        const TemporaryDirectory own(directory.path());
        write_new(own.path() / "manifest", units);
        return capture_snapshot(own.path() / "manifest");
    }
    [[nodiscard]] bool refuses(const std::string& units) const {
        return fails([&] { static_cast<void>(capture(units)); });
    }
};

} // namespace

CPPL_TEST(a_snapshot_reads_back_as_it_was_written) {
    const Project project;
    const Value snapshot =
        project.capture("[" + project.unit("b", "one.json") + "," + project.unit("a", "two.json") + "]");
    write_new(project.file("snapshot"), snapshot.dump());
    CPPL_CHECK_EQ(load_snapshot(project.file("snapshot")).dump(), snapshot.dump());
    CPPL_CHECK_EQ(summarize_snapshot(snapshot).find("units")->as_array().size(), 2u);
    CPPL_CHECK(!compare_snapshots(snapshot, snapshot).review_required);
}

CPPL_TEST(a_report_changed_inside_a_snapshot_is_refused) {
    const Project project;
    const std::string text = project.capture("[" + project.unit("a", "one.json") + "]").dump();
    write_new(project.file("changed"), replaced(text, R"("subject":"kept")", R"("subject":"lost")"));
    CPPL_CHECK(fails([&] { static_cast<void>(load_snapshot(project.file("changed"))); }));
    write_new(project.file("version"), replaced(text, R"("version":1)", R"("version":9)"));
    CPPL_CHECK(fails([&] { static_cast<void>(load_snapshot(project.file("version"))); }));
}

CPPL_TEST(a_manifest_names_each_unit_once_and_a_report_for_it) {
    const Project project;
    CPPL_CHECK(project.refuses("[]"));
    CPPL_CHECK(project.refuses("{}"));
    CPPL_CHECK(project.refuses("[1]"));
    CPPL_CHECK(project.refuses(R"([{"id":"a"}])"));
    CPPL_CHECK(project.refuses("[" + project.unit("", "one.json") + "]"));
    CPPL_CHECK(project.refuses("[" + project.unit("../a", "one.json") + "]"));
    CPPL_CHECK(project.refuses("[" + project.unit("a", "absent.json") + "]"));
    CPPL_CHECK(project.refuses("[" + project.unit("a", "one.json") + "," + project.unit("a", "two.json") + "]"));
    std::string many = "[" + project.unit("u0", "one.json");
    for (int index = 1; index <= 128; ++index) {
        many += "," + project.unit("u" + std::to_string(index), "one.json");
    }
    CPPL_CHECK(project.refuses(many + "]"));
}

CPPL_TEST(a_unit_added_removed_or_changed_needs_a_review) {
    const Project project;
    const Value one = project.capture("[" + project.unit("a", "one.json") + "]");
    const Value changed = project.capture("[" + project.unit("a", "two.json") + "]");
    const Value both = project.capture("[" + project.unit("a", "one.json") + "," + project.unit("b", "two.json") + "]");
    CPPL_CHECK(compare_snapshots(one, changed).review_required);
    CPPL_CHECK_EQ(compare_snapshots(one, both).details.find("added")->as_array().size(), 1u);
    CPPL_CHECK(compare_snapshots(one, both).review_required);
    CPPL_CHECK_EQ(compare_snapshots(both, one).details.find("removed")->as_array().size(), 1u);
    CPPL_CHECK(compare_snapshots(both, one).review_required);
}

CPPL_TEST(an_unresolved_obligation_needs_a_review_even_unchanged) {
    const Project project;
    const Value open = project.capture("[" + project.unit("a", "open.json") + "]");
    CPPL_CHECK(compare_snapshots(open, open).review_required);
}
