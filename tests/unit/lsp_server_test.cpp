// LSP server lifecycle tests

#include "cppl/lsp/position.hpp"
#include "cppl/lsp/protocol.hpp"
#include "cppl/lsp/server.hpp"
#include "cppl/testing/test.hpp"

#include <algorithm>
#include <cstddef>
#include <cstdint>
#include <optional>
#include <string>
#include <string_view>
#include <utility>
#include <vector>

using namespace cppl::lsp;

CPPL_TEST(server_lifecycle) {
    Server server;

    CPPL_CHECK(!server.is_shutting_down());
    CPPL_CHECK(!server.should_exit());

    server.initialize();
    server.initialized();

    CPPL_CHECK(!server.is_shutting_down());
    CPPL_CHECK(!server.should_exit());

    server.shutdown();
    CPPL_CHECK(server.is_shutting_down());
    CPPL_CHECK(!server.should_exit());

    server.exit();
    CPPL_CHECK(server.should_exit());
}

CPPL_TEST(server_sync_kind) {
    // A client sends only what changed.
    Server server;
    CPPL_CHECK(server.sync_kind() == TextDocumentSyncKind::Incremental);
}

CPPL_TEST(server_document_open_publishes_diagnostics) {
    Server server;

    bool published = false;
    std::string published_uri;
    std::vector<Diagnostic> published_diagnostics;

    server.set_diagnostic_publisher([&](const std::string& uri, std::vector<Diagnostic> diags) {
        published = true;
        published_uri = uri;
        published_diagnostics = std::move(diags);
    });

    TextDocumentItem item;
    item.uri = "file:///test.cpp";
    item.text = "law bad(int x);"; // Missing ensures - should generate diagnostic
    item.version = 1;

    server.text_document_did_open(item);

    CPPL_CHECK(published);
    CPPL_CHECK_EQ(published_uri, "file:///test.cpp");
    CPPL_CHECK(!published_diagnostics.empty());
}

CPPL_TEST(a_diagnostic_points_where_the_author_wrote_it) {
    // The buffer is compiled from a scratch copy, preprocessed first, and the
    // preprocessor writes the run of spaces before `frobnicate` as one.
    Server server;
    std::vector<Diagnostic> published;
    server.set_diagnostic_publisher(
        [&published](const std::string&, std::vector<Diagnostic> diagnostics) { published = std::move(diagnostics); });

    TextDocumentItem item;
    item.uri = "file:///spaces.cpp";
    item.text = "proof p(int a)\n    proves (a == a)\n{\n    refl;      frobnicate a;\n}\n";
    item.version = 1;
    server.text_document_did_open(item);

    const auto refusal = std::ranges::find_if(published, [](const Diagnostic& diagnostic) {
        return diagnostic.message.find("'frobnicate' does not begin a proof statement") != std::string::npos;
    });
    CPPL_CHECK(refusal != published.end());
    if (refusal != published.end()) {
        CPPL_CHECK_EQ(refusal->range.start.line, 3u);
        CPPL_CHECK_EQ(refusal->range.start.character, 15u);
    }
}

namespace {

// A server that compiles its documents with the fixtures on the include path,
// as an editor opening this repository would configure it.
Server fixture_server() {
    return Server(CPPL_TEST_DEFAULT_CLANG, {"-std=c++20", "-I" + std::string(CPPL_TEST_FIXTURES_DIR)});
}

std::vector<Diagnostic> published_on_open(Server& server, const std::string& uri, const std::string& text) {
    std::vector<Diagnostic> published;
    server.set_diagnostic_publisher(
        [&published](const std::string&, std::vector<Diagnostic> diagnostics) { published = std::move(diagnostics); });
    TextDocumentItem item;
    item.uri = uri;
    item.text = text;
    item.version = 1;
    server.text_document_did_open(item);
    return published;
}

} // namespace

CPPL_TEST(a_header_error_is_shown_on_the_include_that_brought_the_header_in) {
    // The error is in a header included by a header the document includes. Its
    // line there is past the end of the document, so it cannot be shown there.
    const std::string include = "#include \"negative/includes_broken_declaration.hpp\"";
    Server server = fixture_server();
    const std::vector<Diagnostic> published =
        published_on_open(server, "file:///includer.cpp", "int before;\n\n" + include + "\nint after;\n");

    const auto error = std::ranges::find_if(published, [](const Diagnostic& diagnostic) {
        return diagnostic.message == "in included file: expected expression";
    });
    CPPL_CHECK(error != published.end());
    if (error != published.end()) {
        CPPL_CHECK_EQ(error->range.start.line, 2u);
        CPPL_CHECK_EQ(error->range.start.character, 0u);
        CPPL_CHECK_EQ(error->range.end.line, 2u);
        CPPL_CHECK_EQ(error->range.end.character, static_cast<std::uint32_t>(include.size()));
        // Where it actually is: the header's own URI, at its own line.
        CPPL_CHECK_EQ(error->relatedInformation.size(), std::size_t{1});
        const Location& where = error->relatedInformation[0].location;
        CPPL_CHECK(where.uri.starts_with("file://"));
        CPPL_CHECK(where.uri.ends_with("negative/broken_declaration.hpp"));
        CPPL_CHECK_EQ(where.range.start.line, 6u);
        CPPL_CHECK_EQ(where.range.start.character, 25u);
    }
    CPPL_CHECK(
        std::ranges::all_of(published, [](const Diagnostic& diagnostic) { return diagnostic.range.start.line < 4; }));
}

CPPL_TEST(a_note_in_the_document_points_into_the_document) {
    // Never at the scratch copy the compile read, which is gone by the time
    // the editor follows the link.
    Server server;
    const std::vector<Diagnostic> published = published_on_open(
        server, "file:///noted.cpp", "proof p(int a)\n    proves (a == a)\n{\n    frobnicate a;\n}\n");

    const auto refusal = std::ranges::find_if(published, [](const Diagnostic& diagnostic) {
        return diagnostic.message.find("'frobnicate' does not begin a proof statement") != std::string::npos;
    });
    CPPL_CHECK(refusal != published.end());
    if (refusal != published.end()) {
        CPPL_CHECK(!refusal->relatedInformation.empty());
        for (const DiagnosticRelatedInformation& related : refusal->relatedInformation) {
            CPPL_CHECK_EQ(related.location.uri, std::string("file:///noted.cpp"));
            CPPL_CHECK_EQ(related.location.range.start.line, 3u);
            CPPL_CHECK_EQ(related.location.range.start.character, 4u);
        }
    }
}

CPPL_TEST(a_headers_layout_is_not_reported_in_a_document_that_includes_it) {
    const auto styled = [](const std::vector<Diagnostic>& published) {
        return std::ranges::any_of(published,
                                   [](const Diagnostic& diagnostic) { return diagnostic.code == "cppl.style"; });
    };
    Server server = fixture_server();
    // The same declaration written in the document is reported...
    CPPL_CHECK(styled(published_on_open(server, "file:///inline.cpp",
                                        "verified inline int identity_of(int x) ensures (result == x) { return x; }\n"
                                        "int main() { return identity_of(1); }\n")));
    // ...and included from a header, it is the header's to report.
    CPPL_CHECK(!styled(published_on_open(server, "file:///includes.cpp",
                                         "#include \"negative/unformatted_contract.hpp\"\n"
                                         "int main() { return identity_of(1); }\n")));
}

namespace {

// Whether a published diagnostic has this code and severity, and its message
// says this.
bool published_with(const std::vector<Diagnostic>& published, std::string_view code, DiagnosticSeverity severity,
                    std::string_view text) {
    return std::ranges::any_of(published, [&](const Diagnostic& diagnostic) {
        return diagnostic.code == code && diagnostic.severity == severity &&
               diagnostic.message.find(text) != std::string::npos;
    });
}

} // namespace

CPPL_TEST(a_refusal_of_cpp_clang_accepted_is_not_shown_as_a_cpp_error) {
    // The editor shows the category the command line prints
    // (negative/diagnostic_categories.sh): this C++ is well-formed, and is
    // refused only because it lies outside the fragment this implementation
    // models.
    Server server = fixture_server();
    const std::vector<Diagnostic> published = published_on_open(server, "file:///boundary.cpp",
                                                                "type Cap = unsigned where (self <= 100u);\n"
                                                                "struct Box { Cap c; };\n"
                                                                "Box make() { Box b{1u}; return b; }\n"
                                                                "int main() { Box b = make(); return 0; }\n");
    CPPL_CHECK(published_with(published, "cppl.unsupported", DiagnosticSeverity::Error,
                              "ordinary function 'make' return cannot establish refinement 'Cap'"));
    CPPL_CHECK(published_with(published, "cppl.unsupported", DiagnosticSeverity::Error,
                              "storage 'b' uses refinement 'Cap' outside a modeled verified body"));
    CPPL_CHECK(std::ranges::none_of(
        published, [](const Diagnostic& diagnostic) { return diagnostic.code == "cppl.cpp.semantic"; }));
}

CPPL_TEST(a_partial_correctness_contract_is_shown_as_a_warning_naming_why) {
    // SPEC: CORRECT-002, CORRECT-005, CORRECT-006
    // The warning the command line prints (e2e/partial_correctness.sh), at
    // the function, as a warning and never an error, with the loop it names
    // as related information. A total contract is not warned about.
    Server server = fixture_server();
    const std::vector<Diagnostic> published = published_on_open(server, "file:///partial.cpp",
                                                                "verified unsigned loop_nodec(unsigned n)\n"
                                                                "    ensures (result >= n)\n"
                                                                "{\n"
                                                                "    unsigned i = 0u;\n"
                                                                "    while (i < n)\n"
                                                                "        invariant (i <= n)\n"
                                                                "    {\n"
                                                                "        i = i + 0u;\n"
                                                                "    }\n"
                                                                "    return i;\n"
                                                                "}\n"
                                                                "\n"
                                                                "verified unsigned calls_partial(unsigned n)\n"
                                                                "    ensures (result >= n)\n"
                                                                "{\n"
                                                                "    return loop_nodec(n);\n"
                                                                "}\n"
                                                                "\n"
                                                                "verified unsigned straight(unsigned n)\n"
                                                                "    expects (n < 100u)\n"
                                                                "    ensures (result == n + 1u)\n"
                                                                "{\n"
                                                                "    return n + 1u;\n"
                                                                "}\n");
    const auto loop = std::ranges::find_if(published, [](const Diagnostic& diagnostic) {
        return diagnostic.message.find("the contract of 'loop_nodec' is proven for partial correctness only") !=
               std::string::npos;
    });
    CPPL_CHECK(loop != published.end());
    if (loop != published.end()) {
        CPPL_CHECK_EQ(loop->code, std::string("cppl.partial.correctness"));
        CPPL_CHECK(loop->severity == DiagnosticSeverity::Warning);
        CPPL_CHECK(loop->message.find("states no 'decreases'") != std::string::npos);
        CPPL_CHECK_EQ(loop->range.start.line, 0u);
        CPPL_CHECK_EQ(loop->range.start.character, 18u);
        CPPL_CHECK_EQ(loop->relatedInformation.size(), std::size_t{1});
        if (loop->relatedInformation.size() == 1) {
            CPPL_CHECK_EQ(loop->relatedInformation[0].location.range.start.line, 4u);
            CPPL_CHECK_EQ(loop->relatedInformation[0].location.range.start.character, 4u);
        }
    }
    CPPL_CHECK(published_with(published, "cppl.partial.correctness", DiagnosticSeverity::Warning,
                              "the contract of 'calls_partial' is proven for partial correctness only: it calls "
                              "'loop_nodec', whose termination is not established"));
    CPPL_CHECK(std::ranges::none_of(published, [](const Diagnostic& diagnostic) {
        return diagnostic.code == "cppl.partial.correctness" &&
               diagnostic.message.find("'straight'") != std::string::npos;
    }));
    CPPL_CHECK(std::ranges::none_of(
        published, [](const Diagnostic& diagnostic) { return diagnostic.severity == DiagnosticSeverity::Error; }));
}

CPPL_TEST(server_document_change_republishes) {
    Server server;

    int publish_count = 0;
    server.set_diagnostic_publisher([&](const std::string&, const std::vector<Diagnostic>&) { ++publish_count; });

    TextDocumentItem item;
    item.uri = "file:///test.cpp";
    item.text = "old";
    item.version = 1;
    server.text_document_did_open(item);

    int count_after_open = publish_count;

    VersionedTextDocumentIdentifier id;
    id.uri = "file:///test.cpp";
    id.version = 2;

    std::vector<TextDocumentContentChangeEvent> changes;
    TextDocumentContentChangeEvent change;
    change.text = "new";
    changes.push_back(change);

    server.text_document_did_change(id, changes);

    CPPL_CHECK(publish_count > count_after_open);
}

CPPL_TEST(only_the_current_compile_can_publish_even_after_reopening_identical_text) {
    Server server;
    std::vector<CompileJob> jobs;
    server.set_compile_scheduler([&](CompileJob job, bool) { jobs.push_back(std::move(job)); });
    std::vector<std::string> published;
    server.set_diagnostic_publisher(
        [&](const std::string& uri, const std::vector<Diagnostic>&) { published.push_back(uri); });
    const TextDocumentItem item{"file:///same.cpp", "cpp", 1, "int first;"};
    const TextDocumentItem other{"file:///other.cpp", "cpp", 1, "int other;"};
    server.text_document_did_open(item);
    server.text_document_did_close({item.uri});
    server.text_document_did_open(item);
    server.text_document_did_change({item.uri, 2}, {{std::nullopt, "int changed;"}});
    server.text_document_did_change({item.uri, 3}, {{std::nullopt, item.text}});
    server.text_document_did_open(other);
    CPPL_CHECK_EQ(jobs.size(), std::size_t{5});
    CPPL_CHECK_EQ(published.size(), std::size_t{1}); // clear on close
    // Complete out of order. Neither a matching URI and text nor an
    // unrelated document's more recent edit decides whether to publish.
    CPPL_CHECK(!server.apply_compile(compile(jobs.at(0))));
    CPPL_CHECK(!server.apply_compile(compile(jobs.at(1))));
    CPPL_CHECK(!server.apply_compile(compile(jobs.at(2))));
    CPPL_CHECK_EQ(published.size(), std::size_t{1});
    CPPL_CHECK(server.apply_compile(compile(jobs.at(3))));
    CPPL_CHECK(!server.apply_compile(compile(jobs.at(3))));
    CPPL_CHECK(server.apply_compile(compile(jobs.at(4))));
    CPPL_CHECK_EQ(published.size(), std::size_t{3});
    CPPL_CHECK_EQ(published.at(1), item.uri);
    CPPL_CHECK_EQ(published.at(2), other.uri);
}

CPPL_TEST(server_document_close_clears_diagnostics) {
    Server server;

    std::string last_uri;
    std::vector<Diagnostic> last_diagnostics;

    server.set_diagnostic_publisher([&](const std::string& uri, std::vector<Diagnostic> diags) {
        last_uri = uri;
        last_diagnostics = std::move(diags);
    });

    TextDocumentItem item;
    item.uri = "file:///test.cpp";
    item.text = "content";
    item.version = 1;
    server.text_document_did_open(item);

    TextDocumentIdentifier id;
    id.uri = "file:///test.cpp";
    server.text_document_did_close(id);

    CPPL_CHECK_EQ(last_uri, "file:///test.cpp");
    CPPL_CHECK(last_diagnostics.empty());
}

CPPL_TEST(completion_and_hover_do_not_require_a_diagnostic_publisher) {
    // Opening a document runs the compile that records its decomposition
    // states. That compile must not be skipped when no publisher is
    // installed, or completion would offer nothing for a reason unrelated to
    // the document, and an empty answer would stop meaning "the compiler
    // confirmed no states here".
    Server server;

    TextDocumentItem item;
    item.uri = "file:///nopublisher.cpp";
    item.text = "int main() { return 0; }";
    item.version = 1;
    server.text_document_did_open(item);

    // Ordinary C++ with no `cases` in it: completion and hover are Clang's, and
    // neither faults on a document whose compile ran with no publisher
    // attached.
    TextDocumentIdentifier id;
    id.uri = "file:///nopublisher.cpp";
    const CompletionList completion = server.text_document_completion(id, Position{0, 20});
    CPPL_CHECK(
        std::ranges::any_of(completion.items, [](const CompletionItem& offered) { return offered.label == "main()"; }));
    const std::optional<Hover> hover = server.text_document_hover(id, Position{0, 4});
    CPPL_CHECK(hover.has_value());
    if (hover.has_value()) {
        CPPL_CHECK(hover->contents.find("`main`") != std::string::npos);
    }
}

namespace {

CodeActionRequest code_actions_at(const std::string& uri, Range range, std::vector<std::string> only,
                                  bool automatic = false) {
    CodeActionRequest request;
    request.document.uri = uri;
    request.range = range;
    request.only = std::move(only);
    request.automatic = automatic;
    return request;
}

bool offers(const std::vector<CodeAction>& actions, std::string_view kind) {
    return std::ranges::any_of(actions, [&](const CodeAction& action) { return action.kind == kind; });
}

} // namespace

CPPL_TEST(a_syntax_migration_is_offered_where_it_would_edit) {
    Server server;
    TextDocumentItem item;
    item.uri = "file:///migrate.cpp";
    item.text = "int identity(int x) { return x; }\nlaw l(int x) ensures (identity(x) == x);\n";
    item.version = 1;
    server.text_document_did_open(item);

    // The cursor inside `ensures`, which spans characters 13 to 20 of line 1.
    const std::vector<CodeAction> here =
        server.text_document_code_actions(code_actions_at(item.uri, Range{{1, 15}, {1, 15}}, {"quickfix"}));
    CPPL_CHECK_EQ(here.size(), std::size_t{1});
    CPPL_CHECK_EQ(here[0].title, "Replace Law 'ensures' with 'proves'");
    CPPL_CHECK_EQ(here[0].kind, "quickfix");
    CPPL_CHECK_EQ(here[0].edits.size(), std::size_t{1});
    CPPL_CHECK_EQ(here[0].edits[0].range.start.line, 1u);
    CPPL_CHECK_EQ(here[0].edits[0].range.start.character, 13u);
    CPPL_CHECK_EQ(here[0].edits[0].range.end.character, 20u);
    CPPL_CHECK_EQ(here[0].edits[0].newText, "proves");

    // Elsewhere in the file the migration is not offered.
    CPPL_CHECK(
        server.text_document_code_actions(code_actions_at(item.uri, Range{{0, 4}, {0, 4}}, {"quickfix"})).empty());
}

CPPL_TEST(canonical_formatting_is_a_fix_all_computed_only_when_asked_for) {
    // Formatting runs clang-format, so the editor's automatic requests as the
    // cursor moves never pay for it; asking by kind or by hand does.
    Server server;
    TextDocumentItem item;
    item.uri = "file:///fixall.cpp";
    item.text = "verified int f(int x) ensures (result == x) { return x; }\n";
    item.version = 1;
    server.text_document_did_open(item);
    const Range cursor{{0, 0}, {0, 0}};

    CPPL_CHECK(
        offers(server.text_document_code_actions(code_actions_at(item.uri, cursor, {"source.fixAll"})), kFixAllKind));
    CPPL_CHECK(offers(server.text_document_code_actions(code_actions_at(item.uri, cursor, {"source"})), kFixAllKind));
    CPPL_CHECK(offers(server.text_document_code_actions(code_actions_at(item.uri, cursor, {})), kFixAllKind));
    CPPL_CHECK(!offers(server.text_document_code_actions(code_actions_at(item.uri, cursor, {}, true)), kFixAllKind));
    CPPL_CHECK(
        !offers(server.text_document_code_actions(code_actions_at(item.uri, cursor, {"quickfix"})), kFixAllKind));
    // A kind is matched as a whole segment, not as a string prefix.
    CPPL_CHECK(!offers(server.text_document_code_actions(code_actions_at(item.uri, cursor, {"sour"})), kFixAllKind));
}

CPPL_TEST(code_actions_on_an_unknown_document_are_empty) {
    Server server;
    CPPL_CHECK(server.text_document_code_actions(code_actions_at("file:///never-opened.cpp", Range{}, {})).empty());
}

CPPL_TEST(completion_on_an_unknown_document_is_empty) {
    Server server;
    TextDocumentIdentifier id;
    id.uri = "file:///never-opened.cpp";
    CPPL_CHECK(server.text_document_completion(id, Position{0, 0}).items.empty());
    CPPL_CHECK(!server.text_document_hover(id, Position{0, 0}).has_value());
}

// --- adding the arms a split lacks -------------------------------------------
//
// These open real text, so the server compiles it and records which states
// the compiler matched an arm to; the fix is built from that record alone.

namespace {

const std::string kTwoModes = "enum class Mode : unsigned { idle, busy };\n"
                              "\n"
                              "proof covered(Mode m)\n"
                              "    proves (m == m)\n"
                              "{\n"
                              "    cases m {\n"
                              "        Mode::idle => {\n"
                              "            refl;\n"
                              "        }\n"
                              "    }\n"
                              "}\n";

// The `cases` keyword on line 5, where the diagnostic about the split is.
constexpr Range kSplitKeyword{{5, 4}, {5, 9}};

std::vector<CodeAction> missing_cases_actions(Server& server, const std::string& uri) {
    std::vector<CodeAction> actions = server.text_document_code_actions(code_actions_at(uri, kSplitKeyword, {}));
    std::erase_if(actions, [](const CodeAction& action) { return action.kind != kQuickFixKind; });
    return actions;
}

// `text` with `edit` applied.
std::string applied(const std::string& text, const TextEdit& edit) {
    const PositionMapper mapper(text);
    const std::size_t from = mapper.position_to_byte_offset(edit.range.start);
    const std::size_t to = mapper.position_to_byte_offset(edit.range.end);
    return text.substr(0, from) + edit.newText + text.substr(to);
}

bool mentions(const std::vector<Diagnostic>& diagnostics, std::string_view part) {
    return std::ranges::any_of(
        diagnostics, [&](const Diagnostic& diagnostic) { return diagnostic.message.find(part) != std::string::npos; });
}

// Whether only the lint run's note of what it did not judge, which every C++L
// document carries, is published.
bool clean(const std::vector<Diagnostic>& diagnostics) {
    return std::ranges::all_of(diagnostics,
                               [](const Diagnostic& diagnostic) { return diagnostic.code == "cppl.lint.not-checked"; });
}

} // namespace

CPPL_TEST(a_split_missing_arms_is_offered_them_and_taking_the_fix_makes_it_exhaustive) {
    Server server;
    std::vector<Diagnostic> published;
    server.set_diagnostic_publisher(
        [&published](const std::string&, std::vector<Diagnostic> diagnostics) { published = std::move(diagnostics); });
    TextDocumentItem item;
    item.uri = "file:///modes.cpp";
    item.text = kTwoModes;
    item.version = 1;
    server.text_document_did_open(item);
    CPPL_CHECK(mentions(published, "non-exhaustive cases: 'Mode::busy' has no arm"));

    const std::vector<CodeAction> actions = missing_cases_actions(server, item.uri);
    CPPL_CHECK_EQ(actions.size(), std::size_t{1});
    if (actions.size() == 1 && actions.front().edits.size() == 1) {
        CPPL_CHECK_EQ(actions.front().title, std::string("Add the 2 missing cases"));
        const std::string fixed = applied(item.text, actions.front().edits.front());
        CPPL_CHECK_EQ(fixed, std::string("enum class Mode : unsigned { idle, busy };\n"
                                         "\n"
                                         "proof covered(Mode m)\n"
                                         "    proves (m == m)\n"
                                         "{\n"
                                         "    cases m {\n"
                                         "        Mode::idle => {\n"
                                         "            refl;\n"
                                         "        }\n"
                                         "\n"
                                         "        Mode::busy => {\n"
                                         "        }\n"
                                         "\n"
                                         "        unnamed(value) => {\n"
                                         "        }\n"
                                         "    }\n"
                                         "}\n"));

        // The compiler takes the arms: the split is exhaustive, and what is
        // left is the proof of each new arm.
        server.text_document_did_change({item.uri, 2}, {TextDocumentContentChangeEvent{std::nullopt, fixed}});
        CPPL_CHECK(!mentions(published, "non-exhaustive"));
        CPPL_CHECK(!mentions(published, "duplicate case"));
        CPPL_CHECK(mentions(published, "leaves a goal open"));
        CPPL_CHECK(missing_cases_actions(server, item.uri).empty());
    }
}

// SPEC: INDUCT-003, INDUCT-005
CPPL_TEST(induction_completion_and_fix_skip_taken_predecessor_names) {
    Server server;
    std::vector<Diagnostic> published;
    server.set_diagnostic_publisher(
        [&published](const std::string&, std::vector<Diagnostic> diagnostics) { published = std::move(diagnostics); });
    TextDocumentItem item;
    item.uri = "file:///induction.cpp";
    item.text = "proof same(unsigned pred, unsigned pred1)\n"
                "    proves (pred == pred)\n"
                "{\n"
                "    induction pred {\n"
                "        zero => { refl; }\n"
                "    }\n"
                "}\n";
    item.version = 1;
    server.text_document_did_open(item);
    CPPL_CHECK(mentions(published, "non-exhaustive induction"));
    const auto completion = server.text_document_completion({item.uri}, {5, 4});
    CPPL_CHECK_EQ(completion.items.size(), std::size_t{1});
    CPPL_CHECK(completion.items.front().insertText.starts_with("successor(pred2) => {"));
    const auto hover = server.text_document_hover({item.uri}, {5, 4});
    CPPL_CHECK(hover.has_value());
    CPPL_CHECK(hover->contents.find("successor(pred2)") != std::string::npos);
    const auto actions = server.text_document_code_actions(code_actions_at(item.uri, {{3, 4}, {3, 4}}, {"quickfix"}));
    CPPL_CHECK_EQ(actions.size(), std::size_t{1});
    CPPL_CHECK_EQ(actions.front().edits.size(), std::size_t{1});
    const std::string fixed = applied(item.text, actions.front().edits.front());
    CPPL_CHECK(fixed.find("successor(pred2) => {") != std::string::npos);
    server.text_document_did_change({item.uri, 2}, {TextDocumentContentChangeEvent{std::nullopt, fixed}});
    CPPL_CHECK(!mentions(published, "duplicates an enclosing"));
    CPPL_CHECK(mentions(published, "leaves a goal open"));

    // The suggestion must never relax the check on a name the author writes.
    std::string duplicate = fixed;
    duplicate.replace(duplicate.find("pred2"), 5, "pred");
    server.text_document_did_change({item.uri, 3}, {TextDocumentContentChangeEvent{std::nullopt, duplicate}});
    CPPL_CHECK(mentions(published, "induction binder 'pred' duplicates an enclosing value name"));
}

// SPEC: CASE-006, CASE-017, CASE-018
CPPL_TEST(a_nested_path_fix_avoids_the_parameter_and_the_outer_binder) {
    Server server;
    std::vector<Diagnostic> published;
    server.set_diagnostic_publisher(
        [&published](const std::string&, std::vector<Diagnostic> diagnostics) { published = std::move(diagnostics); });
    TextDocumentItem item;
    item.uri = "file:///nested.cpp";
    item.text = "enum class Mode : unsigned { idle };\n"
                "verified Mode nested(Mode value, Mode m)\n"
                "    ensures (result == m)\n"
                "{\n"
                "    cases value {\n"
                "        Mode::idle => {\n"
                "        }\n"
                "\n"
                "        unnamed(value1) => {\n"
                "            cases m {\n"
                "                Mode::idle => {\n"
                "                }\n"
                "            }\n"
                "        }\n"
                "    }\n"
                "    return m;\n"
                "}\n";
    item.version = 1;
    server.text_document_did_open(item);
    CPPL_CHECK(mentions(published, "non-exhaustive cases"));
    const auto actions = server.text_document_code_actions(code_actions_at(item.uri, {{9, 12}, {9, 17}}, {"quickfix"}));
    CPPL_CHECK_EQ(actions.size(), std::size_t{1});
    CPPL_CHECK_EQ(actions.front().edits.size(), std::size_t{1});
    const std::string fixed = applied(item.text, actions.front().edits.front());
    CPPL_CHECK(fixed.find("unnamed(value2) => {") != std::string::npos);
    server.text_document_did_change({item.uri, 2}, {TextDocumentContentChangeEvent{std::nullopt, fixed}});
    CPPL_CHECK(clean(published));
}

CPPL_TEST(an_arm_written_with_an_alias_is_not_offered_again) {
    // `One::alias` names the state `One::one`: only the residual is missing,
    // and adding `One::one` would be refused as a duplicate case.
    Server server;
    TextDocumentItem item;
    item.uri = "file:///aliased.cpp";
    item.text = "enum class One : unsigned { one = 1u, alias = one };\n"
                "\n"
                "proof covered(One m)\n"
                "    proves (m == m)\n"
                "{\n"
                "    cases m {\n"
                "        One::alias => {\n"
                "            refl;\n"
                "        }\n"
                "    }\n"
                "}\n";
    item.version = 1;
    server.text_document_did_open(item);

    const std::vector<CodeAction> actions = missing_cases_actions(server, item.uri);
    CPPL_CHECK_EQ(actions.size(), std::size_t{1});
    if (actions.size() == 1 && actions.front().edits.size() == 1) {
        CPPL_CHECK_EQ(actions.front().title, std::string("Add the missing case 'unnamed'"));
        CPPL_CHECK(actions.front().edits.front().newText.find("One::one") == std::string::npos);
    }
}

CPPL_TEST(no_arms_are_offered_from_a_compile_of_other_text) {
    // The compiler's record describes the text it compiled. Until a compile
    // of the current text is applied, nothing is offered from it.
    Server server;
    std::vector<CompileJob> pending;
    server.set_compile_scheduler([&pending](CompileJob job, bool) { pending.push_back(std::move(job)); });
    TextDocumentItem item;
    item.uri = "file:///modes.cpp";
    item.text = kTwoModes;
    item.version = 1;
    server.text_document_did_open(item);
    CPPL_CHECK(missing_cases_actions(server, item.uri).empty());

    CPPL_CHECK_EQ(pending.size(), std::size_t{1});
    if (pending.size() == 1) {
        server.apply_compile(compile(pending.front()));
    }
    CPPL_CHECK_EQ(missing_cases_actions(server, item.uri).size(), std::size_t{1});

    // The author writes the `Mode::busy` arm, and the edit is not yet
    // compiled. The split is where it was, so the record still matches it by
    // location, and it says `Mode::busy` has no arm: offering it again would
    // write a duplicate case.
    server.text_document_did_change(
        {item.uri, 2}, {TextDocumentContentChangeEvent{Range{{9, 0}, {9, 0}},
                                                       "        Mode::busy => {\n            refl;\n        }\n"}});
    CPPL_CHECK(missing_cases_actions(server, item.uri).empty());
}

// SPEC: CASE-004
CPPL_TEST(completion_and_hover_count_an_arm_spelled_with_an_alias_after_an_edit) {
    Server server;
    std::vector<Diagnostic> published;
    server.set_diagnostic_publisher(
        [&published](const std::string&, std::vector<Diagnostic> diagnostics) { published = std::move(diagnostics); });
    TextDocumentItem item;
    item.uri = "file:///aliased.cpp";
    item.text = "enum class One : unsigned { one = 1u, alias = one };\n"
                "\n"
                "proof aliased(One s)\n"
                "    proves (s == s)\n"
                "{\n"
                "    cases s {\n"
                "        One::alias => {\n"
                "            refl;\n"
                "        }\n"
                "    }\n"
                "}\n";
    item.version = 1;
    server.text_document_did_open(item);
    CPPL_CHECK(mentions(published, "non-exhaustive cases: 'unnamed' has no arm"));
    const auto labels = [&](Position position) {
        std::vector<std::string> out;
        for (const CompletionItem& offered : server.text_document_completion({item.uri}, position).items) {
            out.push_back(offered.label);
        }
        return out;
    };
    // `One::alias` denotes the state `One::one`: only the residual is owed.
    CPPL_CHECK_EQ(labels({9, 4}), std::vector<std::string>{"unnamed"});
    const auto hover = server.text_document_hover({item.uri}, {9, 4});
    CPPL_CHECK(hover.has_value() && hover->contents.contains("- [x] `One::one` — written as `One::alias`"));

    // While the author types, the record is a compile behind the text. The
    // alias arm is still written, so the state is still accounted for.
    std::vector<CompileJob> held;
    server.set_compile_scheduler([&held](CompileJob job, bool) { held.push_back(std::move(job)); });
    std::string typing = item.text;
    typing.insert(typing.find("    }\n}"), "\n");
    server.text_document_did_change({item.uri, 2}, {TextDocumentContentChangeEvent{std::nullopt, typing}});
    CPPL_CHECK_EQ(labels({10, 4}), std::vector<std::string>{"unnamed"});

    // The author replaces the alias arm with the residual's. The state the
    // alias covered is owed again, though no compile has said so yet, and the
    // residual, spelled as its label, is not.
    const std::string replaced = "enum class One : unsigned { one = 1u, alias = one };\n"
                                 "\n"
                                 "proof aliased(One s)\n"
                                 "    proves (s == s)\n"
                                 "{\n"
                                 "    cases s {\n"
                                 "        unnamed(value) => {\n"
                                 "            refl;\n"
                                 "        }\n"
                                 "    }\n"
                                 "}\n";
    server.text_document_did_change({item.uri, 3}, {TextDocumentContentChangeEvent{std::nullopt, replaced}});
    CPPL_CHECK_EQ(labels({9, 4}), std::vector<std::string>{"One::one"});
    CPPL_CHECK(!held.empty());
}
