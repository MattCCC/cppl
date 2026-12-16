// The proof state at a statement, in hover: what the goal was and what the
// statement left, from the states the compile recorded
// (src/lsp/include/cppl/lsp/proof_state_view.hpp). A statement closes a goal
// only in a proof the kernel accepted.

#include "cppl/driver/buffer_compile.hpp"
#include "cppl/lsp/document.hpp"
#include "cppl/lsp/position.hpp"
#include "cppl/lsp/proof_state_view.hpp"
#include "cppl/lsp/protocol.hpp"
#include "cppl/lsp/server.hpp"
#include "cppl/obligations/proof_states.hpp"
#include "cppl/obligations/status.hpp"
#include "cppl/source/location.hpp"
#include "cppl/testing/test.hpp"

#include <cstddef>
#include <fstream>
#include <ios>
#include <optional>
#include <sstream>
#include <string>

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

bool has(const std::string& text, const std::string& part) {
    return text.find(part) != std::string::npos;
}

// What hover shows `into` bytes into the first `needle` after `after`.
std::string shown(const std::string& name, const std::string& after, const std::string& needle, std::size_t into = 0) {
    const std::string text = read_fixture(name);
    const std::size_t start = text.find(after);
    const std::size_t at = start == std::string::npos ? start : text.find(needle, start);
    if (at == std::string::npos) {
        ::cppl::testing::fail(__FILE__, __LINE__, "no '" + needle + "' after '" + after + "' in " + name);
    }
    Server server(CPPL_TEST_DEFAULT_CLANG, {"-std=c++20", "-I" + kFixtures});
    TextDocumentItem item;
    item.uri = "file:///work/proof.cpp";
    item.text = text;
    item.version = 1;
    server.text_document_did_open(item);
    TextDocumentIdentifier id;
    id.uri = item.uri;
    const std::optional<Hover> found =
        server.text_document_hover(id, PositionMapper(text).byte_offset_to_position(at + into));
    return found.has_value() ? found->contents : std::string("none");
}

} // namespace

CPPL_TEST(a_statement_of_an_accepted_proof_shows_its_goal_and_what_it_leaves) {
    const std::string proof = "proof increment_is_stable_holds";
    const std::string assume = shown("conditional_proof.cpp", proof, "assume premise", 2);
    CPPL_CHECK(has(assume, "**proof state** at `assume premise`"));
    CPPL_CHECK(has(assume, "- assuming `add_one(x) == x`\n- to prove `add_one(x) == x`\n"));
    CPPL_CHECK(has(assume, "It leaves:\n\n- given `premise` : `add_one(x) == x`\n- to prove `add_one(x) == x`"));
    CPPL_CHECK(!has(assume, "closes the goal"));

    const std::string exact = shown("conditional_proof.cpp", proof, "exact premise");
    CPPL_CHECK(has(exact, "- given `premise` : `add_one(x) == x`"));
    CPPL_CHECK(has(exact, "It closes the goal, in a proof the kernel accepted."));
}

CPPL_TEST(a_statement_of_a_refused_proof_closes_nothing) {
    const std::string offered = shown("negative/false_proof.cpp", "proof add_one_changes_nothing_holds", "refl");
    CPPL_CHECK(has(offered, "to prove `add_one(x) == x`"));
    CPPL_CHECK(has(offered, "It offers evidence for the goal, in a proof the kernel did not accept."));
    CPPL_CHECK(!has(offered, "closes the goal"));

    // The statement that is refused is the one that says so, and the one before
    // it does not.
    const std::string three = "proof stable_means_three_holds";
    const std::string refused = shown("negative/proof_states.cpp", three, "exact premise");
    CPPL_CHECK(has(refused, "The statement is refused; its diagnostic says why."));
    CPPL_CHECK(!has(refused, "closes the goal"));
    const std::string before = shown("negative/proof_states.cpp", three, "assume premise");
    CPPL_CHECK(has(before, "to prove `x == 3`"));
    CPPL_CHECK(has(before, "The kernel did not accept this proof."));
    CPPL_CHECK(!has(before, "is refused"));

    const std::string open = shown("negative/proof_states.cpp", "proof stable_means_four_holds", "assume premise");
    CPPL_CHECK(has(open, "no statement is written for this goal"));
    CPPL_CHECK(!has(open, "closes the goal"));
}

CPPL_TEST(each_arm_of_an_induction_is_a_goal_of_its_own) {
    const std::string split = shown("induction.cpp", "zero_add", "induction ");
    CPPL_CHECK(has(split, "- case 'zero'\n"));
    CPPL_CHECK(has(split, "- case 'successor(pred)'\n"));
    CPPL_CHECK(has(split, "`add(0, pred) == pred`"));
    CPPL_CHECK(!has(split, "`#"));
}

CPPL_TEST(a_state_recorded_for_an_older_text_is_not_shown) {
    DocumentManager documents;
    TextDocumentItem item;
    item.uri = "file:///stale.cpp";
    item.text = "law l(int x)\n    proves (x == x);\nproof p(int x)\n    proves (l(x))\n{\n    refl;\n}\n";
    item.version = 2;
    documents.open(item);
    Document* document = documents.get(item.uri);
    CPPL_CHECK(document != nullptr);
    if (document == nullptr) {
        return;
    }
    obligations::ProofState state;
    state.statement = "refl";
    state.location = source::SourceLocation{document->path(), 6, 5};
    state.goal = "x == x";
    state.outcome = obligations::GoalOutcome::Offered;
    obligations::ProofTrace proof;
    proof.name = "p";
    proof.accepted = true;
    proof.states = {state};
    driver::ObligationRecord record;
    record.status = obligations::Status::Proven;
    record.proofs = {proof};

    const std::size_t at = item.text.find("refl");
    document->set_verification(true, {record}, 1);
    CPPL_CHECK(!proof_state_hover(*document, at).has_value());
    document->set_verification(true, {record}, 2);
    const std::optional<Hover> current = proof_state_hover(*document, at);
    CPPL_CHECK(current.has_value());
    if (current.has_value()) {
        CPPL_CHECK(has(current->contents, "It closes the goal, in a proof the kernel accepted."));
    }
    // Only the keyword is the statement's own.
    CPPL_CHECK(!proof_state_hover(*document, item.text.find("proves (l(x))")).has_value());
}
