// Law coverage read off a real compile (cppl/driver/coverage.hpp): which
// claims reference, exercise and constrain each entry of
// `fixtures/law_coverage.cpp`, through compile_buffer, the call an editor
// makes, so the model the CLI prints and the one an editor reads are one.
// Asking for coverage must change nothing that is verified.

#include "cppl/diagnostics/diagnostic.hpp"
#include "cppl/driver/buffer_compile.hpp"
#include "cppl/driver/coverage.hpp"
#include "cppl/obligations/status.hpp"
#include "cppl/testing/test.hpp"

#include <cstddef>
#include <fstream>
#include <ios>
#include <optional>
#include <sstream>
#include <string>
#include <vector>

using namespace cppl;

namespace {

std::string read_fixture(const std::string& name) {
    const std::string path = std::string(CPPL_TEST_FIXTURES_DIR) + "/" + name;
    std::ifstream stream(path, std::ios::binary);
    if (!stream) {
        ::cppl::testing::fail(__FILE__, __LINE__, "could not read fixture '" + path + "'");
    }
    std::ostringstream buffer;
    buffer << stream.rdbuf();
    return buffer.str();
}

driver::BufferCompileOutcome compile(const std::string& text, bool coverage, diagnostics::Engine& engine) {
    driver::BufferCompileRequest request;
    request.virtual_path = std::string(CPPL_TEST_FIXTURES_DIR) + "/law_coverage.cpp";
    request.text = text;
    request.clang = CPPL_TEST_DEFAULT_CLANG;
    request.clang_arguments = {"-std=c++20"};
    request.record_coverage = coverage;
    return driver::compile_buffer(request, engine);
}

// One list of uses as `<claim> <link>` pairs, in order.
std::string spelled(const std::vector<driver::CoverageUse>& uses, const driver::LawCoverage& coverage) {
    std::string text;
    for (const driver::CoverageUse& use : uses) {
        const driver::CoverageClaim& claim = coverage.claims.at(use.claim);
        text += (text.empty() ? "" : "; ") + claim.subject + " " + driver::describe(use.link);
    }
    return text;
}

const driver::CoverageEntry* find(const driver::LawCoverage& coverage, const std::string& name) {
    for (const driver::CoverageEntry& entry : coverage.entries) {
        if (entry.name == name) {
            return &entry;
        }
    }
    return nullptr;
}

struct Expected {
    std::string name;
    std::string constrained;
    std::string exercised;
    std::string referenced;
};

void check_entry(const driver::LawCoverage& coverage, const Expected& expected) {
    const driver::CoverageEntry* entry = find(coverage, expected.name);
    if (entry == nullptr) {
        ::cppl::testing::fail(__FILE__, __LINE__, "no entry '" + expected.name + "'");
        return;
    }
    CPPL_CHECK_EQ(spelled(entry->constrained, coverage), expected.constrained);
    CPPL_CHECK_EQ(spelled(entry->exercised, coverage), expected.exercised);
    CPPL_CHECK_EQ(spelled(entry->referenced, coverage), expected.referenced);
}

std::optional<obligations::Status> status_of(const driver::LawCoverage& coverage, const std::string& subject) {
    for (const driver::CoverageClaim& claim : coverage.claims) {
        if (claim.subject == subject) {
            return claim.status;
        }
    }
    return std::nullopt;
}

} // namespace

CPPL_TEST(each_entry_is_referenced_exercised_and_constrained_apart) {
    diagnostics::Engine engine;
    const driver::BufferCompileOutcome outcome = compile(read_fixture("law_coverage.cpp"), true, engine);
    CPPL_CHECK(outcome.verified);
    const driver::LawCoverage& coverage = outcome.coverage;
    CPPL_CHECK_EQ(coverage.entries.size(), std::size_t{10});

    // A proven law naming an enumerator in its premise, which restricts its
    // parameter, so it holds of no other case; and one quantified over the
    // type, which holds of every case.
    check_entry(coverage, {"Level::low", "low_is_zero named; ranked every-value",
                           "ranked arm; below_high arm; settle arm", "low_is_zero named"});
    // A trusted law, and a step of a proof, reference and never constrain.
    check_entry(coverage, {"Level::mid", "ranked every-value", "ranked arm; below_high arm; settle arm",
                           "mid_assumed named; mid_in_a_step named"});
    // An unresolved contract references and never constrains, though its
    // conclusion holds of every case; a case ruled out in a proof or on a
    // runtime path is exercised as such.
    check_entry(coverage, {"Level::high", "ranked every-value", "ranked arm; below_high ruled-out; settle ruled-out",
                           "wrong named"});
    // A proof of one instance of a law constrains what it names.
    check_entry(coverage, {"Level::spare", "ranked every-value; spare_ranked named",
                           "ranked arm; below_high ruled-out; settle ruled-out", "spare_ranked named"});
    check_entry(coverage, {"Range::lo", "", "", ""});
    check_entry(coverage, {"Range::hi", "wide named", "", "wide named"});
    check_entry(coverage, {"rank", "low_is_zero named; ranked named", "",
                           "low_is_zero named; ranked named; mid_assumed named; all_low named; mid_in_a_step named; "
                           "wrong named"});
    check_entry(coverage, {"settle", "settle contract", "", "settle contract"});
    check_entry(coverage, {"wrong", "", "", "wrong contract"});

    // Aliases name one case, and the residual case is no enumerator.
    const driver::CoverageEntry* high = find(coverage, "Level::high");
    CPPL_CHECK(high != nullptr);
    if (high != nullptr) {
        CPPL_CHECK(high->aliases == std::vector<std::string>{"Level::top"});
    }
    CPPL_CHECK(find(coverage, "Level::top") == nullptr);
    CPPL_CHECK(find(coverage, "unnamed") == nullptr);

    CPPL_CHECK(status_of(coverage, "mid_assumed") == obligations::Status::Trusted);
    CPPL_CHECK(status_of(coverage, "wrong") == obligations::Status::Unresolved);
    CPPL_CHECK(status_of(coverage, "all_low") == obligations::Status::Unresolved);
    CPPL_CHECK(status_of(coverage, "ranked") == obligations::Status::Proven);
    const driver::CoverageEntry* rank = find(coverage, "rank");
    CPPL_CHECK(rank != nullptr);
    if (rank != nullptr) {
        CPPL_CHECK(rank->exported);
        CPPL_CHECK(rank->kind == driver::CoverageKind::Function);
    }
    const driver::CoverageEntry* lo = find(coverage, "Range::lo");
    CPPL_CHECK(lo != nullptr);
    if (lo != nullptr) {
        CPPL_CHECK(lo->kind == driver::CoverageKind::Field);
        CPPL_CHECK(!lo->declaration.file.empty());
    }
}

CPPL_TEST(asking_for_coverage_changes_nothing_verified) {
    const std::string text = read_fixture("law_coverage.cpp");
    diagnostics::Engine with_engine;
    diagnostics::Engine without_engine;
    const driver::BufferCompileOutcome with = compile(text, true, with_engine);
    const driver::BufferCompileOutcome without = compile(text, false, without_engine);
    CPPL_CHECK(without.coverage.entries.empty());
    CPPL_CHECK(without.coverage.claims.empty());
    CPPL_CHECK_EQ(with.verified, without.verified);
    CPPL_CHECK_EQ(with.claims.size(), without.claims.size());
    for (std::size_t index = 0; index < with.claims.size() && index < without.claims.size(); ++index) {
        CPPL_CHECK(with.claims[index].status == without.claims[index].status);
        CPPL_CHECK_EQ(with.claims[index].identity, without.claims[index].identity);
    }
    CPPL_CHECK_EQ(with_engine.diagnostics().size(), without_engine.diagnostics().size());
}

CPPL_TEST(the_same_unit_has_the_same_coverage) {
    const std::string text = read_fixture("law_coverage.cpp");
    diagnostics::Engine first_engine;
    diagnostics::Engine second_engine;
    const driver::LawCoverage first = compile(text, true, first_engine).coverage;
    const driver::LawCoverage second = compile(text, true, second_engine).coverage;
    CPPL_CHECK_EQ(first.entries.size(), second.entries.size());
    for (std::size_t index = 0; index < first.entries.size() && index < second.entries.size(); ++index) {
        CPPL_CHECK_EQ(first.entries[index].name, second.entries[index].name);
        CPPL_CHECK_EQ(spelled(first.entries[index].constrained, first),
                      spelled(second.entries[index].constrained, second));
        CPPL_CHECK_EQ(spelled(first.entries[index].referenced, first),
                      spelled(second.entries[index].referenced, second));
    }
}

CPPL_TEST(a_unit_never_verified_has_no_coverage) {
    diagnostics::Engine engine;
    const driver::BufferCompileOutcome outcome =
        compile("enum class E : unsigned { a = 0u };\nlaw broken(E e)\n    proves (;\n", true, engine);
    CPPL_CHECK(!outcome.verified);
    CPPL_CHECK(outcome.coverage.entries.empty());
    CPPL_CHECK(outcome.coverage.claims.empty());
}
