// Programs the developer tools run: no shell, and ended with everything they
// started when they take too long or write too much.

#include "cppl/devtools/process.hpp"
#include "cppl/devtools/temporary_directory.hpp"
#include "cppl/testing/test.hpp"

#include <chrono>
#include <cstddef>
#include <filesystem>
#include <string>
#include <thread>
#include <vector>

using namespace cppl::devtools;

namespace {

ProcessResult shell(const std::string& script, const ProcessOptions& options = {}) {
    return run_process("sh", {"-c", script}, options);
}

ProcessOptions within(std::chrono::milliseconds timeout) {
    ProcessOptions options;
    options.timeout = timeout;
    return options;
}

} // namespace

CPPL_TEST(a_program_answers_with_its_status_and_both_streams) {
    const ProcessResult result = shell("echo out; echo err >&2; exit 3");
    CPPL_CHECK(result.ending == Ending::Exited);
    CPPL_CHECK_EQ(result.status, 3);
    CPPL_CHECK_EQ(result.out, "out\n");
    CPPL_CHECK_EQ(result.err, "err\n");
    CPPL_CHECK(result.refused());
    CPPL_CHECK(!result.succeeded());
}

CPPL_TEST(arguments_reach_a_program_as_they_are) {
    const ProcessResult result = run_process("printf", {"%s|", "a b", "$(id)", "*", "; exit 1"});
    CPPL_CHECK(result.succeeded());
    CPPL_CHECK_EQ(result.out, "a b|$(id)|*|; exit 1|");
}

CPPL_TEST(a_program_reads_the_input_given_or_none) {
    ProcessOptions options;
    options.input = std::string(std::size_t{1} << 20U, 'x');
    CPPL_CHECK_EQ(run_process("cat", {}, options).out, options.input);
    CPPL_CHECK(run_process("cat", {}).out.empty());
    // One that reads nothing does not stop this process from writing it.
    CPPL_CHECK(run_process("true", {}, options).succeeded());
}

CPPL_TEST(a_program_that_cannot_be_run_is_not_a_refusal) {
    const ProcessResult result = run_process("/no/such/program", {});
    CPPL_CHECK(!result.succeeded());
    CPPL_CHECK(!result.refused());
    CPPL_CHECK(!result.error.empty());
}

CPPL_TEST(a_crash_is_not_a_refusal) {
    const ProcessResult result = shell("kill -SEGV $$");
    CPPL_CHECK(result.ending == Ending::Signaled);
    CPPL_CHECK(!result.refused());
}

CPPL_TEST(the_timeout_ends_the_program_and_what_it_started) {
    const TemporaryDirectory work;
    const std::filesystem::path mark = work.path() / "mark";
    const auto begun = std::chrono::steady_clock::now();
    const ProcessResult result =
        shell("(sleep 1; echo alive > '" + mark.string() + "') & sleep 60", within(std::chrono::milliseconds(200)));
    CPPL_CHECK(result.ending == Ending::TimedOut);
    CPPL_CHECK(!result.succeeded());
    CPPL_CHECK(!result.refused());
    CPPL_CHECK(std::chrono::steady_clock::now() - begun < std::chrono::seconds(30));
    std::this_thread::sleep_for(std::chrono::milliseconds(1500));
    CPPL_CHECK(!std::filesystem::exists(mark));
}

CPPL_TEST(closing_its_output_does_not_free_a_program_from_the_timeout) {
    const ProcessResult result = shell("exec >&- 2>&-; sleep 60", within(std::chrono::milliseconds(200)));
    CPPL_CHECK(result.ending == Ending::TimedOut);
}

CPPL_TEST(too_much_output_ends_a_program) {
    ProcessOptions options;
    options.output_limit = std::size_t{1} << 16U;
    const ProcessResult result = shell("while :; do echo xxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxx; done", options);
    CPPL_CHECK(result.ending == Ending::OutputLimit);
    CPPL_CHECK(!result.succeeded());
}

CPPL_TEST(what_a_program_writes_can_stand_in_json) {
    const ProcessResult result = run_process("printf", {R"(a\377b)"});
    CPPL_CHECK_EQ(result.to_json().find("stdout")->as_string(), "a\xEF\xBF\xBD"
                                                                "b");
}
