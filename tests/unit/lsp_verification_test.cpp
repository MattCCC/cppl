// Verification status in the editor: a lens over each Law, proof and verified
// function, and the verdicts in hover, copied from the kernel's verdicts
// (src/lsp/include/cppl/lsp/verification.hpp).

#include "cppl/driver/buffer_compile.hpp"
#include "cppl/lsp/document.hpp"
#include "cppl/lsp/position.hpp"
#include "cppl/lsp/protocol.hpp"
#include "cppl/lsp/server.hpp"
#include "cppl/lsp/verification.hpp"
#include "cppl/obligations/obligation.hpp"
#include "cppl/obligations/status.hpp"
#include "cppl/source/location.hpp"
#include "cppl/testing/test.hpp"

#include <algorithm>
#include <cstddef>
#include <fstream>
#include <ios>
#include <optional>
#include <sstream>
#include <string>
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

Server make_server() {
    return Server(CPPL_TEST_DEFAULT_CLANG, {"-std=c++20", "-I" + kFixtures});
}

void open(Server& server, const std::string& uri, const std::string& text) {
    TextDocumentItem item;
    item.uri = uri;
    item.text = text;
    item.version = 1;
    server.text_document_did_open(item);
}

Position position_of(const std::string& text, const std::string& needle, std::size_t into = 0) {
    const std::size_t at = text.find(needle);
    if (at == std::string::npos) {
        ::cppl::testing::fail(__FILE__, __LINE__, "no '" + needle + "' in the text");
    }
    return PositionMapper(text).byte_offset_to_position(at + into);
}

std::vector<CodeLens> lenses(Server& server, const std::string& uri) {
    TextDocumentIdentifier id;
    id.uri = uri;
    return server.text_document_code_lens(id).value_or(std::vector<CodeLens>{});
}

// The lens over the name at `position`, or "none".
std::string lens_at(const std::vector<CodeLens>& found, const Position& position) {
    for (const CodeLens& lens : found) {
        if (lens.range.start.line == position.line && lens.range.start.character == position.character) {
            return lens.title;
        }
    }
    return "none";
}

std::string hover_text(Server& server, const std::string& uri, const Position& position) {
    TextDocumentIdentifier id;
    id.uri = uri;
    const std::optional<Hover> found = server.text_document_hover(id, position);
    return found.has_value() ? found->contents : std::string("none");
}

bool has(const std::string& text, const std::string& part) {
    return text.find(part) != std::string::npos;
}

std::size_t occurrences(const std::string& text, const std::string& part) {
    std::size_t count = 0;
    for (std::size_t at = text.find(part); at != std::string::npos; at = text.find(part, at + part.size())) {
        ++count;
    }
    return count;
}

} // namespace

CPPL_TEST(a_law_the_kernel_accepted_is_proven_and_a_false_one_is_not) {
    // The matched pair: the same shape of declaration, one true and one false.
    Server server = make_server();
    const std::string proven = read_fixture("identity_law.cpp");
    const std::string refused = read_fixture("false_law.cpp");
    open(server, "file:///identity_law.cpp", proven);
    open(server, "file:///false_law.cpp", refused);
    CPPL_CHECK_EQ(
        lens_at(lenses(server, "file:///identity_law.cpp"), position_of(proven, "law identity_returns_input", 4)),
        std::string("PROVEN"));
    const std::string title =
        lens_at(lenses(server, "file:///false_law.cpp"), position_of(refused, "law add_one_changes_nothing", 4));
    CPPL_CHECK(title.starts_with("UNRESOLVED"));
    CPPL_CHECK(!has(title, "PROVEN"));
    // Hover states the verdict, the goal, and why it is not proven.
    const std::string shown =
        hover_text(server, "file:///false_law.cpp", position_of(refused, "law add_one_changes_nothing", 4));
    CPPL_CHECK(has(shown, "**UNRESOLVED** law proposition"));
    CPPL_CHECK(has(shown, "Goal: `"));
    CPPL_CHECK(has(shown, "Why: "));
    CPPL_CHECK(!has(shown, "**PROVEN**"));
}

// SPEC: SCHEMA-001, SCHEMA-008, SCHEMA-026, SCHEMA-067
CPPL_TEST(mathematical_lenses_use_the_written_declarations_and_the_checked_claims) {
    Server server = make_server();
    const std::string uri = "file:///algebra.cpp";
    const std::string text = R"(
law compose(@Type T,@Fn<T,T,T> op,T x,T y,T z,T w)
    expects(forall(T a,T b,T c){op(op(a,b),c)==op(a,op(b,c))})
    proves(op(op(op(x,y),z),w)==op(x,op(y,op(z,w))));
law sum(@N x,@N y,@N z,@N w)
    proves(((x+y)+z)+w==x+(y+(z+w)))
    { exact compose(@N,lambda(@N a,@N b){a+b},x,y,z,w); }
law ordinary(unsigned x) proves(x==x);
)";
    open(server, uri, text);
    const auto found = lenses(server, uri);
    CPPL_CHECK_EQ(found.size(), std::size_t{3});
    for (const auto* name : {"law compose", "law sum", "law ordinary"}) {
        const auto position = position_of(text, name, 4);
        CPPL_CHECK_EQ(lens_at(found, position), std::string("PROVEN"));
        CPPL_CHECK(has(hover_text(server, uri, position), "**PROVEN** law proposition"));
    }
}

CPPL_TEST(mathematical_errors_point_to_the_offending_token_in_the_editor) {
    Server server = make_server();
    std::vector<Diagnostic> published;
    server.set_diagnostic_publisher(
        [&published](const std::string&, std::vector<Diagnostic> diagnostics) { published = std::move(diagnostics); });
    const std::string uri = "file:///keywords.cpp";
    const std::string text = "law malformed(@Type T,\n    T as) proves(true);";
    open(server, uri, text);
    const auto where = position_of(text, "as)");
    CPPL_CHECK(std::ranges::any_of(published, [&](const Diagnostic& issue) {
        return has(issue.message, "expected an identifier before 'as'") && issue.range.start.line == where.line &&
               issue.range.start.character == where.character;
    }));
    CPPL_CHECK(!has(lens_at(lenses(server, uri), position_of(text, "malformed")), "PROVEN"));
}

CPPL_TEST(a_proof_and_the_laws_it_proves_are_proven_with_their_evidence) {
    Server server = make_server();
    const std::string text = read_fixture("written_proof.cpp");
    open(server, "file:///written_proof.cpp", text);
    const std::vector<CodeLens> found = lenses(server, "file:///written_proof.cpp");
    CPPL_CHECK_EQ(lens_at(found, position_of(text, "law identity_returns_input", 4)), std::string("PROVEN"));
    // A proof of a Law has no obligation of its own: it is the Law's evidence.
    CPPL_CHECK_EQ(lens_at(found, position_of(text, "proof identity_returns_input_holds", 6)),
                  std::string("PROVEN as the evidence for law identity_returns_input"));
    const std::string shown =
        hover_text(server, "file:///written_proof.cpp", position_of(text, "proof identity_returns_input_holds", 6));
    CPPL_CHECK(has(shown, "**PROVEN** law proposition"));
    CPPL_CHECK(has(shown, "Evidence: written proof 'identity_returns_input_holds', accepted by the kernel"));
}

CPPL_TEST(a_refused_proof_leaves_its_law_and_itself_unproven) {
    // The evidence written for a false Law does not hold, and neither lens may
    // say otherwise.
    Server server = make_server();
    const std::string text = "pure unsigned plus_one(unsigned x) {\n"
                             "    return x + 1u;\n"
                             "}\n"
                             "law off_by_one(unsigned x)\n"
                             "    proves (plus_one(x) == x);\n"
                             "proof off_by_one_holds(unsigned x)\n"
                             "    proves (off_by_one(x))\n"
                             "{\n"
                             "    refl;\n"
                             "}\n";
    open(server, "file:///work/refused.cpp", text);
    const std::vector<CodeLens> found = lenses(server, "file:///work/refused.cpp");
    const std::string law = lens_at(found, position_of(text, "law off_by_one", 4));
    const std::string proof = lens_at(found, position_of(text, "proof off_by_one_holds", 6));
    // The kernel refused the evidence the proof supplied, so the proof is what
    // left the Law open.
    CPPL_CHECK(law.starts_with("UNRESOLVED"));
    CPPL_CHECK(proof.starts_with("UNRESOLVED"));
    CPPL_CHECK(has(proof, "as the evidence for law off_by_one"));
    CPPL_CHECK(!has(law, "PROVEN"));
    CPPL_CHECK(!has(proof, "PROVEN"));
}

CPPL_TEST(a_trusted_law_is_trusted_and_what_rests_on_it_says_so) {
    Server server = make_server();
    const std::string text = read_fixture("trust_closure.cpp");
    open(server, "file:///trust_closure.cpp", text);
    const std::vector<CodeLens> found = lenses(server, "file:///trust_closure.cpp");
    CPPL_CHECK_EQ(lens_at(found, position_of(text, "trusted law sensor_identity", 12)),
                  std::string("TRUSTED: an explicit assumption"));
    // SPEC: TRUSTED-003
    // A memory proposition has no obligation, and is shown TRUSTED all the same,
    // never proven and never unverified.
    CPPL_CHECK_EQ(lens_at(found, position_of(text, "trusted law device_window", 12)),
                  std::string("TRUSTED: an explicit assumption"));
    const std::string first = lens_at(found, position_of(text, "proof first_link", 6));
    CPPL_CHECK(first.starts_with("PROVEN relative to trusted "));
    CPPL_CHECK(has(first, "sensor_identity"));
    // Hover says which accesses it admits, and never calls them a goal.
    const std::string window =
        hover_text(server, "file:///trust_closure.cpp", position_of(text, "trusted law device_window", 12));
    CPPL_CHECK(has(window, "**TRUSTED**"));
    CPPL_CHECK(has(window, "Admits: `"));
    CPPL_CHECK(has(window, "Assuming: `"));
    CPPL_CHECK(!has(window, "Goal: "));
    const std::string identity =
        hover_text(server, "file:///trust_closure.cpp", position_of(text, "trusted law sensor_identity", 12));
    CPPL_CHECK(has(identity, "Goal: `"));
    CPPL_CHECK(!has(identity, "Admits: "));
}

// SPEC: TUBOUND-014, STDMODEL-018, RUNTIMECHECK-014
// TRUST.md TCB-REPORT-002, TCB-REPORT-004, TCB-REPORT-005
// A claim is shown with everything the trust report says it rests on, including
// what arrives only through a proof it uses or a verified function it calls:
// the editor never shows a bare PROVEN where the report names a dependency.
CPPL_TEST(a_proven_claim_names_what_it_rests_on_through_what_it_uses) {
    Server server = make_server();
    const std::string trust = read_fixture("trust_closure.cpp");
    open(server, "file:///trust_closure.cpp", trust);
    const std::vector<CodeLens> trusted = lenses(server, "file:///trust_closure.cpp");
    const std::string second = lens_at(trusted, position_of(trust, "proof second_link", 6));
    CPPL_CHECK(second.starts_with("PROVEN relative to trusted "));
    CPPL_CHECK(has(second, "sensor_identity"));
    const std::string calls = lens_at(trusted, position_of(trust, "verified unsigned calls_never_seven", 18));
    CPPL_CHECK(has(calls, "relative to trusted broken_counter"));

    const std::string unsafe = read_fixture("unsafe_boundary.cpp");
    open(server, "file:///unsafe_boundary.cpp", unsafe);
    const std::string passes = lens_at(lenses(server, "file:///unsafe_boundary.cpp"),
                                       position_of(unsafe, "verified unsigned passes_reading", 18));
    CPPL_CHECK(has(passes, "the unsafe block at "));

    const std::string sequences = read_fixture("containers.cpp");
    open(server, "file:///containers.cpp", sequences);
    const std::string via =
        lens_at(lenses(server, "file:///containers.cpp"), position_of(sequences, "verified std::size_t via_call", 21));
    CPPL_CHECK(has(via, "the std::vector model"));

    const std::string validation = read_fixture("runtime_validation.cpp");
    open(server, "file:///runtime_validation.cpp", validation);
    const std::string through = lens_at(lenses(server, "file:///runtime_validation.cpp"),
                                        position_of(validation, "verified int through_validation", 13));
    CPPL_CHECK(has(through, "the runtime validation of Positive at "));
    CPPL_CHECK(!has(through, "RUNTIME-CHECKED"));
}

// TRUST.md 36.3, TCB-REPORT-002, TCB-REPORT-004, TCB-REPORT-005: the editor
// names the closure `e2e/provenance_matrix.sh` pins in both reports, for every
// claim of the matrix: each dependency once however many paths reach it, and
// none that no path reaches.
CPPL_TEST(every_claim_of_the_provenance_matrix_names_exactly_its_closure) {
    Server server = make_server();
    const std::string text = read_fixture("provenance_matrix.cpp");
    open(server, "file:///provenance_matrix.cpp", text);
    const std::vector<CodeLens> found = lenses(server, "file:///provenance_matrix.cpp");
    const std::string first_law = "broken_counter";
    const std::string second_law = "broken_again";
    const std::string block = "the unsafe block at /provenance_matrix.cpp:76";
    const std::string vector = "the std::vector model";
    const std::string string = "the std::basic_string<char> model";
    const std::string validation = "the runtime validation of Positive at /provenance_matrix.cpp:99";
    struct Expected {
        std::string declaration;
        std::vector<std::string> closure;
    };
    const std::vector<Expected> table = {
        {"verified unsigned trusted_source(", {first_law}},
        {"verified unsigned trusted_source_again(", {second_law}},
        {"verified unsigned unsafe_source(", {block}},
        {"verified unsigned vector_source(", {vector}},
        {"verified unsigned string_source(", {string}},
        {"verified int validation_source(", {validation}},
        {"verified unsigned trusted_hop_1(", {first_law}},
        {"verified unsigned trusted_hop_2(", {first_law}},
        {"verified unsigned trusted_hop_3(", {first_law}},
        {"verified unsigned trusted_right(", {first_law}},
        {"verified unsigned trusted_diamond(", {first_law}},
        {"verified unsigned unsafe_hop_1(", {block}},
        {"verified unsigned unsafe_hop_2(", {block}},
        {"verified unsigned unsafe_hop_3(", {block}},
        {"verified unsigned unsafe_right(", {block}},
        {"verified unsigned unsafe_diamond(", {block}},
        {"verified unsigned vector_hop_1(", {vector}},
        {"verified unsigned vector_hop_2(", {vector}},
        {"verified unsigned vector_hop_3(", {vector}},
        {"verified unsigned vector_right(", {vector}},
        {"verified unsigned vector_diamond(", {vector}},
        {"verified int validation_hop_1(", {validation}},
        {"verified int validation_hop_2(", {validation}},
        {"verified int validation_hop_3(", {validation}},
        {"verified int validation_right(", {validation}},
        {"verified int validation_diamond(", {validation}},
        {"verified unsigned trusted_even(", {first_law}},
        {"verified unsigned trusted_odd(", {first_law}},
        {"verified unsigned vector_even(", {vector}},
        {"verified unsigned vector_odd(", {vector}},
        {"verified unsigned two_laws(", {first_law, second_law}},
        {"verified unsigned two_models(", {vector, string}},
        {"verified unsigned everything(", {first_law, block, vector, string, validation}},
        {"verified unsigned plain(", {}},
        {"verified unsigned beside(", {}},
    };
    const std::vector<std::string> every = {first_law, second_law, block, vector, string, validation};
    for (const Expected& row : table) {
        const std::size_t name = row.declaration.find(' ', std::string("verified ").size()) + 1;
        const std::string title = lens_at(found, position_of(text, row.declaration, name));
        CPPL_CHECK(title.starts_with("PROVEN"));
        CPPL_CHECK(!has(title, "RUNTIME-CHECKED"));
        CPPL_CHECK(!has(title, "never_reached"));
        CPPL_CHECK_EQ(has(title, "relative to"), !row.closure.empty());
        for (const std::string& dependency : every) {
            const bool expected = std::find(row.closure.begin(), row.closure.end(), dependency) != row.closure.end();
            if (occurrences(title, dependency) != (expected ? 1u : 0u)) {
                ::cppl::testing::fail(
                    __FILE__, __LINE__,
                    "the lens of '" + row.declaration + "' reads '" + title + "', which should " +
                        (expected ? "name '" + dependency + "' once" : "not name '" + dependency + "'"));
            }
        }
    }
    // The hover of the claim that reaches every kind names every kind too.
    const std::string shown =
        hover_text(server, "file:///provenance_matrix.cpp", position_of(text, "verified unsigned everything(", 18));
    for (const std::string& dependency : {first_law, block, vector, string, validation}) {
        CPPL_CHECK(has(shown, dependency));
    }
    CPPL_CHECK(!has(shown, second_law));
}

CPPL_TEST(a_verified_function_sums_up_its_obligations) {
    Server server = make_server();
    const std::string text = read_fixture("verified_functions.cpp");
    open(server, "file:///verified_functions.cpp", text);
    const std::string title =
        lens_at(lenses(server, "file:///verified_functions.cpp"), position_of(text, "verified unsigned inc", 18));
    CPPL_CHECK(title == "PROVEN" || title.starts_with("PROVEN: all "));
    const std::string shown =
        hover_text(server, "file:///verified_functions.cpp", position_of(text, "verified unsigned inc", 18));
    CPPL_CHECK(has(shown, "**verified function** `inc`"));
    CPPL_CHECK(has(shown, "**PROVEN** "));
    // TRUST.md 7 to 17: what PROVEN is relative to beyond the claim's closure.
    CPPL_CHECK(
        has(shown, "PROVEN relative to the translation from C++ to the core, which is trusted and not verified."));
}

CPPL_TEST(a_compile_that_stopped_before_verification_verifies_nothing) {
    Server server = make_server();
    const std::string text = read_fixture("cppl_with_cpp_type_error.cpp");
    open(server, "file:///cppl_with_cpp_type_error.cpp", text);
    CPPL_CHECK_EQ(lens_at(lenses(server, "file:///cppl_with_cpp_type_error.cpp"),
                          position_of(text, "law identity_returns_input", 4)),
                  std::string("not verified: the compile stopped before verification"));
}

CPPL_TEST(a_verdict_for_an_older_version_is_not_shown) {
    // The records a compile left describe the text it compiled. Once the
    // buffer has moved on, they are shown for nothing.
    DocumentManager documents;
    TextDocumentItem item;
    item.uri = "file:///stale.cpp";
    item.text = "law l(int x)\n    proves (x == x);\n";
    item.version = 2;
    documents.open(item);
    Document* document = documents.get("file:///stale.cpp");
    driver::ObligationRecord record;
    record.origin = obligations::Origin::LawProposition;
    record.subject = "l";
    record.location = source::SourceLocation{document->path(), 1, 5};
    record.status = obligations::Status::Proven;
    document->set_verification(true, {record}, 1);
    CPPL_CHECK(verification_lenses(*document).empty());
    document->set_verification(true, {record}, 2);
    const std::vector<CodeLens> current = verification_lenses(*document);
    CPPL_CHECK_EQ(current.size(), std::size_t{1});
    CPPL_CHECK_EQ(current.front().title, std::string("PROVEN"));
}

CPPL_TEST(lenses_of_an_unknown_document_are_null) {
    Server server = make_server();
    TextDocumentIdentifier id;
    id.uri = "file:///never-opened.cpp";
    CPPL_CHECK(!server.text_document_code_lens(id).has_value());
}

// The counterexample the compile found is shown where its diagnostic is, and in
// hover beside the verdict it leaves unchanged; a proven law gets none.
// SPEC: CEX-001, CEX-002
CPPL_TEST(a_counterexample_is_shown_beside_the_verdict_it_does_not_change) {
    Server server = make_server();
    std::vector<Diagnostic> published;
    server.set_diagnostic_publisher(
        [&published](const std::string&, std::vector<Diagnostic> diagnostics) { published = std::move(diagnostics); });
    const std::string refused = read_fixture("false_law.cpp");
    open(server, "file:///false_law.cpp", refused);
    const auto failure = std::ranges::find_if(published, [](const Diagnostic& diagnostic) {
        return diagnostic.message == "law 'add_one_changes_nothing' is not proven";
    });
    CPPL_CHECK(failure != published.end());
    if (failure != published.end()) {
        CPPL_CHECK(std::ranges::any_of(failure->relatedInformation, [](const DiagnosticRelatedInformation& related) {
            return related.message == "counterexample: the goal is false when x = 0";
        }));
    }
    const std::string shown =
        hover_text(server, "file:///false_law.cpp", position_of(refused, "law add_one_changes_nothing", 4));
    CPPL_CHECK(has(shown, "**UNRESOLVED** law proposition"));
    CPPL_CHECK(has(shown, "Counterexample: the goal is false when x = 0"));

    const std::string proven = read_fixture("identity_law.cpp");
    open(server, "file:///identity_law.cpp", proven);
    const std::string held =
        hover_text(server, "file:///identity_law.cpp", position_of(proven, "law identity_returns_input", 4));
    CPPL_CHECK(has(held, "**PROVEN**"));
    CPPL_CHECK(!has(held, "Counterexample"));
}
