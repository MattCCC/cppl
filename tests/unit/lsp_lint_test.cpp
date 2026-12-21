// Lint findings in the editor (tools/cppl-lsp/README.md, "Lint findings"):
// what `cppl-dev lint` reports of a document, from the compile the server runs
// anyway, under the rule's code and at its level, configured by the
// workspace's `cppl-lint.json`, suppressed by comments in the text as the
// editor holds it, and never a second copy of a compiler diagnostic, whose own
// level and suppression follow the run's. What an editor's compile cannot
// judge is named, never passed off as clean.

#include "cppl/devtools/lint.hpp"
#include "cppl/diagnostics/diagnostic.hpp"
#include "cppl/lsp/buffer_lint.hpp"
#include "cppl/lsp/linter.hpp"
#include "cppl/lsp/position.hpp"
#include "cppl/lsp/protocol.hpp"
#include "cppl/lsp/server.hpp"
#include "cppl/lsp/uri.hpp"
#include "cppl/testing/test.hpp"

#include <algorithm>
#include <cstddef>
#include <cstdint>
#include <filesystem>
#include <fstream>
#include <ios>
#include <iterator>
#include <optional>
#include <random>
#include <sstream>
#include <string>
#include <string_view>
#include <system_error>
#include <utility>
#include <vector>

using namespace cppl;
using namespace cppl::lsp;

namespace {

const std::string kFixtures = CPPL_TEST_FIXTURES_DIR;

std::string read_fixture(const std::string& name) {
    std::ifstream stream(kFixtures + "/" + name, std::ios::binary);
    if (!stream) {
        ::cppl::testing::fail(__FILE__, __LINE__, "could not read fixture '" + name + "'");
    }
    std::ostringstream buffer;
    buffer << stream.rdbuf();
    return buffer.str();
}

// A directory of the test's own, removed with it: a workspace root.
class Workspace {
  public:
    Workspace() {
        std::random_device seed;
        path_ = std::filesystem::temp_directory_path() / ("cppl-lsp-lint-" + std::to_string(seed()));
        std::filesystem::create_directories(path_);
    }
    Workspace(const Workspace&) = delete;
    Workspace& operator=(const Workspace&) = delete;
    ~Workspace() {
        std::error_code error;
        std::filesystem::remove_all(path_, error);
    }

    [[nodiscard]] const std::filesystem::path& path() const {
        return path_;
    }

    void write(const std::string& name, const std::string& text) const {
        std::ofstream(path_ / name, std::ios::binary) << text;
    }

  private:
    std::filesystem::path path_;
};

// An editor with the server: what was last published for the document.
class Editor {
  public:
    explicit Editor(std::vector<std::string> roots = {})
        : server_(CPPL_TEST_DEFAULT_CLANG, {"-std=c++20", "-I" + kFixtures}) {
        server_.set_diagnostic_publisher(
            [this](const std::string&, std::vector<Diagnostic> diagnostics) { published_ = std::move(diagnostics); });
        server_.initialize({}, std::move(roots));
    }

    void open(const std::filesystem::path& path, const std::string& text) {
        uri_ = path_to_uri(path.string());
        TextDocumentItem item;
        item.uri = uri_;
        item.text = text;
        item.version = version_;
        server_.text_document_did_open(item);
    }

    void change(const std::string& text) {
        server_.text_document_did_change({uri_, ++version_}, {TextDocumentContentChangeEvent{std::nullopt, text}});
    }

    [[nodiscard]] std::vector<Diagnostic> coded(std::string_view code) const {
        std::vector<Diagnostic> out;
        std::ranges::copy_if(published_, std::back_inserter(out),
                             [code](const Diagnostic& diagnostic) { return diagnostic.code == code; });
        return out;
    }

    [[nodiscard]] const std::vector<Diagnostic>& published() const {
        return published_;
    }

  private:
    Server server_;
    std::string uri_;
    std::int32_t version_ = 1;
    std::vector<Diagnostic> published_;
};

// The 0-based line of the first line of `text` that starts with `start`.
std::uint32_t line_of(const std::string& text, std::string_view start) {
    std::uint32_t line = 0;
    std::istringstream lines(text);
    for (std::string read; std::getline(lines, read); ++line) {
        if (read.starts_with(start)) {
            return line;
        }
    }
    ::cppl::testing::fail(__FILE__, __LINE__, "no line starts with '" + std::string(start) + "'");
}

const std::string kNeverReturns = "verified int never_returns";
const std::string kLoopNodec = "verified unsigned loop_nodec";

// The compiler's warning that loop_nodec is proven partially, as published.
std::vector<Diagnostic> loop_nodec_warnings(const Editor& editor) {
    std::vector<Diagnostic> out;
    std::ranges::copy_if(editor.published(), std::back_inserter(out), [](const Diagnostic& diagnostic) {
        return diagnostic.message.find("the contract of 'loop_nodec' is proven for partial correctness only") !=
               std::string::npos;
    });
    return out;
}

} // namespace

CPPL_TEST(a_finding_of_the_linter_is_published_under_its_rule_where_the_compiler_placed_it) {
    const std::string text = read_fixture("exceptions.cpp");
    Editor editor;
    editor.open(kFixtures + "/exceptions.cpp", text);
    const std::vector<Diagnostic> vacuous = editor.coded("cppl.contract.vacuous");
    CPPL_CHECK_EQ(vacuous.size(), std::size_t{1});
    if (!vacuous.empty()) {
        CPPL_CHECK(vacuous.front().severity == DiagnosticSeverity::Warning);
        CPPL_CHECK_EQ(vacuous.front().source, std::string("cppl-lint"));
        CPPL_CHECK_EQ(vacuous.front().range.start.line, line_of(text, kNeverReturns));
        CPPL_CHECK(vacuous.front().message.find("'never_returns' holds vacuously") != std::string::npos);
    }
}

CPPL_TEST(a_suppression_counts_in_the_text_the_editor_holds_before_it_is_saved) {
    const std::string text = read_fixture("exceptions.cpp");
    const std::size_t at = text.find(kNeverReturns);
    CPPL_CHECK(at != std::string::npos);
    const std::string suppressed = text.substr(0, at) +
                                   "// cppl-lint: allow cppl.contract.vacuous -- throws on every path by design\n" +
                                   text.substr(at);
    Editor editor;
    editor.open(kFixtures + "/exceptions.cpp", suppressed);
    CPPL_CHECK(editor.coded("cppl.contract.vacuous").empty());
    // The comment is taken out again, unsaved: the finding is back.
    editor.change(text);
    CPPL_CHECK_EQ(editor.coded("cppl.contract.vacuous").size(), std::size_t{1});
    // A malformed comment is reported where it is written.
    editor.change(text.substr(0, at) + "// cppl-lint: allow cppl.contract.vacuous\n" + text.substr(at));
    const std::vector<Diagnostic> invalid = editor.coded("cppl.lint.suppression-invalid");
    CPPL_CHECK_EQ(invalid.size(), std::size_t{1});
    if (!invalid.empty()) {
        CPPL_CHECK(invalid.front().severity == DiagnosticSeverity::Error);
        CPPL_CHECK_EQ(invalid.front().range.start.line, line_of(text, kNeverReturns));
    }
}

CPPL_TEST(a_compiler_diagnostic_is_published_once_not_again_as_a_finding) {
    Editor editor;
    editor.open(kFixtures + "/negative/arith_division_by_zero.cpp",
                read_fixture("negative/arith_division_by_zero.cpp"));
    const auto division = std::ranges::count_if(editor.published(), [](const Diagnostic& diagnostic) {
        return diagnostic.message.find("division by zero") != std::string::npos;
    });
    CPPL_CHECK_EQ(division, 1);
    CPPL_CHECK(std::ranges::none_of(editor.published(), [](const Diagnostic& diagnostic) {
        return diagnostic.code.starts_with("cppl.compiler.");
    }));
}

CPPL_TEST(what_the_editor_does_not_judge_is_named_on_the_first_line_as_a_hint) {
    Editor editor;
    editor.open(kFixtures + "/trust_closure.cpp", read_fixture("trust_closure.cpp"));
    // The claims the results document records are judged...
    CPPL_CHECK_EQ(editor.coded("cppl.claim.trusted").size(), std::size_t{5});
    // ...and none that only a trust report or the whole project shows.
    for (const std::string_view rule :
         {"cppl.trust.unused", "cppl.claim.rests-on-trusted", "cppl.law.unused", "cppl.lint.suppression-unused"}) {
        CPPL_CHECK(editor.coded(rule).empty());
    }
    const std::vector<Diagnostic> note = editor.coded("cppl.lint.not-checked");
    CPPL_CHECK_EQ(note.size(), std::size_t{1});
    if (!note.empty()) {
        CPPL_CHECK(note.front().severity == DiagnosticSeverity::Hint);
        CPPL_CHECK_EQ(note.front().range.start.line, std::uint32_t{0});
        for (const devtools::lint::Rule& rule : devtools::lint::rules()) {
            const bool named = note.front().message.find(std::string(rule.id) + ",") != std::string::npos ||
                               note.front().message.ends_with(rule.id);
            CPPL_CHECK_EQ(named, rule.project || rule.report);
        }
    }
}

CPPL_TEST(ordinary_cpp_is_not_linted) {
    Editor editor;
    editor.open(kFixtures + "/ordinary.cpp", "int twice(int x) { return 2 * x; }\n");
    CPPL_CHECK(editor.published().empty());
}

CPPL_TEST(the_workspace_configuration_sets_levels_and_suppressions) {
    const Workspace workspace;
    const std::string text = read_fixture("exceptions.cpp");
    const std::filesystem::path document = workspace.path() / "src" / "exceptions.cpp";
    workspace.write("cppl-lint.json", R"({"format": "cppl-lint-config", "version": 1, "rules": {)"
                                      R"("cppl.contract.vacuous": "error", "cppl.lint.not-checked": "off"}})");
    {
        Editor editor({workspace.path().string()});
        editor.open(document, text);
        const std::vector<Diagnostic> vacuous = editor.coded("cppl.contract.vacuous");
        CPPL_CHECK_EQ(vacuous.size(), std::size_t{1});
        if (!vacuous.empty()) {
            CPPL_CHECK(vacuous.front().severity == DiagnosticSeverity::Error);
        }
        CPPL_CHECK(editor.coded("cppl.lint.not-checked").empty());
    }
    // A suppression's path is relative to the workspace root.
    workspace.write("cppl-lint.json", R"({"format": "cppl-lint-config", "version": 1, "suppressions": [)"
                                      R"({"rule": "cppl.contract.vacuous", "path": "src/exceptions.cpp",)"
                                      R"( "reason": "throws on every path by design"}]})");
    {
        Editor editor({workspace.path().string()});
        editor.open(document, text);
        CPPL_CHECK(editor.coded("cppl.contract.vacuous").empty());
    }
}

CPPL_TEST(a_configuration_that_cannot_be_read_is_said_and_nothing_is_passed_off_as_clean) {
    const Workspace workspace;
    workspace.write("cppl-lint.json",
                    R"({"format": "cppl-lint-config", "version": 1, "rules": {"no.such.rule": "off"}})");
    Editor editor({workspace.path().string()});
    editor.open(workspace.path() / "exceptions.cpp", read_fixture("exceptions.cpp"));
    const std::vector<Diagnostic> unavailable = editor.coded("cppl.lsp.lint-unavailable");
    CPPL_CHECK_EQ(unavailable.size(), std::size_t{1});
    if (!unavailable.empty()) {
        CPPL_CHECK(unavailable.front().severity == DiagnosticSeverity::Warning);
        CPPL_CHECK(unavailable.front().message.find("no.such.rule") != std::string::npos);
    }
    CPPL_CHECK(std::ranges::none_of(editor.published(), [](const Diagnostic& diagnostic) {
        return diagnostic.source == "cppl-lint" && diagnostic.code != "cppl.lsp.lint-unavailable";
    }));
}

CPPL_TEST(a_document_is_linted_under_the_deepest_workspace_root_that_holds_it) {
    const std::filesystem::path base = std::filesystem::temp_directory_path() / "project";
    const std::vector<std::filesystem::path> roots{base, base / "nested", base / "nest"};
    CPPL_CHECK(lint_root((base / "nested" / "src" / "a.cpp").string(), roots) == base / "nested");
    CPPL_CHECK(lint_root((base / "nested_too" / "a.cpp").string(), roots) == base);
    CPPL_CHECK(lint_root((base / "a.cpp").string(), {base / ""}) == base);
    const std::filesystem::path elsewhere = std::filesystem::temp_directory_path() / "elsewhere" / "b.cpp";
    CPPL_CHECK(lint_root(elsewhere.string(), roots) == elsewhere.parent_path());
}

CPPL_TEST(a_finding_is_placed_and_linked_as_a_compiler_diagnostic_is) {
    const std::string text = "int a;\nint b;\nint c;\n";
    const PositionMapper mapper(text);
    const PublishedDocument document{"/project/a.cpp", "file:///project/a.cpp", nullptr};
    devtools::lint::Finding finding;
    finding.rule = "cppl.claim.rests-on-trusted";
    finding.level = devtools::lint::Level::Note;
    finding.message = "law 'l' is PROVEN relative to trusted Laws";
    finding.location = {.file = "/project/a.cpp", .line = 2, .column = 5};
    finding.related = {
        {.message = "rests on trusted Law 't'", .location = {.file = "/project/a.cpp", .line = 3, .column = 1}},
        {.message = "rests on trusted Law 'u'", .location = {.file = "/project/u.hpp", .line = 7, .column = 2}}};
    const Diagnostic shown = Linter{}.convert_finding(finding, mapper, document);
    CPPL_CHECK_EQ(shown.code, std::string("cppl.claim.rests-on-trusted"));
    CPPL_CHECK(shown.severity == DiagnosticSeverity::Information);
    CPPL_CHECK_EQ(shown.range.start.line, std::uint32_t{1});
    CPPL_CHECK_EQ(shown.range.start.character, std::uint32_t{4});
    CPPL_CHECK_EQ(shown.relatedInformation.size(), std::size_t{2});
    if (shown.relatedInformation.size() == 2) {
        CPPL_CHECK_EQ(shown.relatedInformation[0].location.uri, document.uri);
        CPPL_CHECK_EQ(shown.relatedInformation[0].location.range.start.line, std::uint32_t{2});
        CPPL_CHECK_EQ(shown.relatedInformation[1].location.uri, path_to_uri("/project/u.hpp"));
        CPPL_CHECK_EQ(shown.relatedInformation[1].location.range.start.line, std::uint32_t{6});
    }
    // One in a header is shown as a compiler diagnostic there is.
    finding.location.file = "/project/u.hpp";
    const Diagnostic elsewhere = Linter{}.convert_finding(finding, mapper, document);
    CPPL_CHECK(elsewhere.message.starts_with("in included file: "));
    CPPL_CHECK_EQ(elsewhere.relatedInformation.front().location.uri, path_to_uri("/project/u.hpp"));
}

CPPL_TEST(a_compiler_warning_is_suppressed_in_the_editor_as_the_linter_suppresses_it) {
    const std::string text = read_fixture("partial_correctness.cpp");
    Editor editor;
    editor.open(kFixtures + "/partial_correctness.cpp", text);
    const std::vector<Diagnostic> shown = loop_nodec_warnings(editor);
    CPPL_CHECK_EQ(shown.size(), std::size_t{1});
    if (!shown.empty()) {
        CPPL_CHECK(shown.front().severity == DiagnosticSeverity::Warning);
    }
    const std::size_t others = editor.published().size();
    const std::size_t at = text.find(kLoopNodec);
    editor.change(text.substr(0, at) +
                  "// cppl-lint: allow cppl.compiler.partial-correctness -- ends when the caller stops it\n" +
                  text.substr(at));
    CPPL_CHECK(loop_nodec_warnings(editor).empty());
    // Only that one: the comment covers its own line and the next.
    CPPL_CHECK_EQ(editor.published().size(), others - 1);
}

CPPL_TEST(the_workspace_configuration_sets_a_compiler_warnings_level_in_the_editor) {
    const Workspace workspace;
    const std::string text = read_fixture("partial_correctness.cpp");
    workspace.write("cppl-lint.json", R"({"format": "cppl-lint-config", "version": 1, "rules": {)"
                                      R"("cppl.compiler.partial-correctness": "error"}})");
    {
        Editor editor({workspace.path().string()});
        editor.open(workspace.path() / "partial_correctness.cpp", text);
        const std::vector<Diagnostic> shown = loop_nodec_warnings(editor);
        CPPL_CHECK_EQ(shown.size(), std::size_t{1});
        if (!shown.empty()) {
            CPPL_CHECK(shown.front().severity == DiagnosticSeverity::Error);
        }
    }
    workspace.write("cppl-lint.json", R"({"format": "cppl-lint-config", "version": 1, "rules": {)"
                                      R"("cppl.compiler.partial-correctness": "off"}})");
    {
        Editor editor({workspace.path().string()});
        editor.open(workspace.path() / "partial_correctness.cpp", text);
        // Every warning of the rule is off, not only loop_nodec's.
        CPPL_CHECK(std::ranges::none_of(editor.published(), [](const Diagnostic& diagnostic) {
            return diagnostic.message.find("partial correctness only") != std::string::npos;
        }));
    }
}

CPPL_TEST(a_compiler_diagnostic_the_run_has_no_finding_for_is_kept_as_it_is) {
    diagnostics::Diagnostic warning;
    warning.severity = diagnostics::Severity::Warning;
    warning.category = diagnostics::Category::PartialCorrectness;
    warning.location = {.file = "/project/a.cpp", .line = 3, .column = 1};
    warning.message = "the contract of 'f' is proven for partial correctness only";
    BufferLint lint;
    lint.ran = true;
    lint.levels = {{"cppl.compiler.style", devtools::lint::Level::Off}};
    std::vector<diagnostics::Diagnostic> diagnostics{warning};
    configure_diagnostics(lint, diagnostics);
    CPPL_CHECK_EQ(diagnostics.size(), std::size_t{1});
    CPPL_CHECK(diagnostics.front().severity == diagnostics::Severity::Warning);
    // A run that failed changes nothing, whatever its configuration said.
    lint.levels = {{"cppl.compiler.partial-correctness", devtools::lint::Level::Off}};
    lint.failure = "the configuration cannot be read";
    configure_diagnostics(lint, diagnostics);
    CPPL_CHECK_EQ(diagnostics.size(), std::size_t{1});
    // Turned off, it is dropped.
    lint.failure.clear();
    configure_diagnostics(lint, diagnostics);
    CPPL_CHECK(diagnostics.empty());
}

CPPL_TEST(a_suppressed_finding_drops_the_diagnostic_where_it_is_not_its_twin_elsewhere) {
    // The same warning twice, as two instantiations give it: the comment covers
    // one place, and the other is still shown.
    diagnostics::Diagnostic warning;
    warning.severity = diagnostics::Severity::Warning;
    warning.category = diagnostics::Category::PartialCorrectness;
    warning.location = {.file = "/project/a.cpp", .line = 3, .column = 5};
    warning.message = "the contract of 'f' is proven for partial correctness only";
    diagnostics::Diagnostic twin = warning;
    twin.location.line = 7;
    BufferLint lint;
    lint.ran = true;
    devtools::lint::Finding suppressed;
    suppressed.rule = "cppl.compiler.partial-correctness";
    suppressed.level = devtools::lint::Level::Warning;
    suppressed.message = warning.message;
    suppressed.location = {.file = "/project/a.cpp", .line = 3, .column = 5};
    suppressed.suppressed = devtools::lint::Suppressed{.kind = "in-source", .reason = "by design"};
    devtools::lint::Finding shown = suppressed;
    shown.location.line = 7;
    shown.level = devtools::lint::Level::Error;
    shown.suppressed.reset();
    lint.outcome.findings = {suppressed, shown};
    // A header's warning at the same line and column is another place too.
    diagnostics::Diagnostic header = warning;
    header.location.file = "/project/a.hpp";
    std::vector<diagnostics::Diagnostic> diagnostics{warning, twin, header};
    configure_diagnostics(lint, diagnostics);
    CPPL_CHECK_EQ(diagnostics.size(), std::size_t{2});
    if (diagnostics.size() == 2) {
        CPPL_CHECK_EQ(diagnostics[0].location.line, std::uint32_t{7});
        CPPL_CHECK(diagnostics[0].severity == diagnostics::Severity::Error);
        CPPL_CHECK_EQ(diagnostics[1].location.file, std::string("/project/a.hpp"));
        CPPL_CHECK(diagnostics[1].severity == diagnostics::Severity::Warning);
    }
}
