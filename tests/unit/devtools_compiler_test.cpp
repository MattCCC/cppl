// The compiler's verdicts as the developer tools read them from its output.

#include "cppl/devtools/compiler.hpp"
#include "cppl/devtools/files.hpp"
#include "cppl/devtools/process.hpp"
#include "cppl/testing/test.hpp"

#include <string>
#include <vector>

using namespace cppl::devtools;

namespace {

ProcessResult finished(int status, const std::string& out) {
    ProcessResult result;
    result.ending = Ending::Exited;
    result.status = status;
    result.out = out;
    return result;
}

const std::string kProven = "a.cpp:2:5: PROVEN function contract 'kept' [obligation 1f]: verified-path-composition\n";
const std::string kOpen = "a.cpp:4:12: UNRESOLVED function contract 'kept' [obligation 2e]: goal: x: y\n";

} // namespace

CPPL_TEST(a_verdict_line_is_read_into_its_parts) {
    const std::vector<Verdict> read = verdicts(kProven + kOpen + "2 obligations: 1 PROVEN, 0 TRUSTED, 1 UNRESOLVED\n");
    const std::vector<Verdict> expected = {
        {.status = "PROVEN", .claim = "function contract", .subject = "kept", .reason = "verified-path-composition"},
        {.status = "UNRESOLVED", .claim = "function contract", .subject = "kept", .reason = "goal: x: y"}};
    CPPL_CHECK(read == expected);
}

CPPL_TEST(text_that_only_resembles_a_verdict_is_none) {
    CPPL_CHECK(verdicts("note: PROVEN function contract 'kept'\n").empty());
    CPPL_CHECK(verdicts("a.cpp:2: PROVEN function contract 'kept'\n").empty());
    CPPL_CHECK(verdicts("a.cpp:2:5: PROVEN function contract\n").empty());
    CPPL_CHECK(verdicts("a.cpp:2:5: PROVEN 'kept\n").empty());
    CPPL_CHECK(verdicts(":2:5: PROVEN x 'kept'\n").empty());
    CPPL_CHECK(verdicts("").empty());
}

CPPL_TEST(a_proof_needs_success_and_nothing_left_open) {
    CPPL_CHECK(proves(finished(0, kProven), "kept"));
    CPPL_CHECK(!proves(finished(0, kProven), "other"));
    CPPL_CHECK(!proves(finished(0, ""), "kept"));
    CPPL_CHECK(!proves(finished(1, kProven), "kept"));
    CPPL_CHECK(!proves(finished(0, kProven + kOpen), "kept"));
}

CPPL_TEST(a_refusal_needs_an_unresolved_obligation_of_the_subject) {
    CPPL_CHECK(refuses(finished(1, kOpen), "kept"));
    CPPL_CHECK(!refuses(finished(1, kOpen), "other"));
    CPPL_CHECK(!refuses(finished(0, kOpen), "kept"));
    CPPL_CHECK(!refuses(finished(1, "a.cpp:1:1: error: no such name\n"), "kept"));
    ProcessResult crashed = finished(11, kOpen);
    crashed.ending = Ending::Signaled;
    CPPL_CHECK(!refuses(crashed, "kept"));
}

CPPL_TEST(another_program_is_not_taken_for_the_compiler) {
    bool failed = false;
    try {
        static_cast<void>(Compiler("true").version());
    } catch (const Failure&) {
        failed = true;
    }
    CPPL_CHECK(failed);
}
