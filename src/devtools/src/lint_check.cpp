#include "cppl/devtools/compiler.hpp"
#include "cppl/devtools/files.hpp"
#include "cppl/devtools/lint.hpp"
#include "cppl/devtools/process.hpp"
#include "cppl/devtools/report.hpp"
#include "cppl/json/json.hpp"

#include <algorithm>
#include <cstddef>
#include <exception>
#include <filesystem>
#include <string>
#include <string_view>
#include <utility>
#include <vector>

// One unit, checked by the compiler for `cppl-dev lint`. `cppl check
// --cppl-json` gives the results of every unit. A command that verifies does
// not also write a trust report, so for a unit that verifies, `cppl
// trust-report --cppl-json` is run as well: it prints the report of a unit
// that verifies and nothing for one that does not.
namespace cppl::devtools::lint {

namespace {

// Results of a large unit run to megabytes; a compile that writes more than
// this is refused rather than read.
constexpr std::size_t kResultsLimit = std::size_t{64} << 20U;
constexpr std::size_t kShownError = 400;

std::string first_line(std::string_view text) {
    const std::size_t end = std::min(text.find('\n'), text.size());
    return well_formed_utf8(text.substr(0, std::min(end, kShownError)));
}

std::string ending(const ProcessResult& result) {
    switch (result.ending) {
        case Ending::Exited:
            return "exited " + std::to_string(result.status);
        case Ending::Signaled:
            return "was ended by signal " + std::to_string(result.status);
        case Ending::TimedOut:
            return "did not finish within the timeout";
        case Ending::OutputLimit:
            return "wrote more output than a document may hold";
        case Ending::NotStarted:
            return "could not be started: " + result.error;
    }
    return "ended in an unknown way";
}

struct Run {
    ProcessResult result;
    std::string command;
};

Run compile(const Compiler& compiler, const CheckRequest& request, std::string_view command,
            const std::string& source) {
    std::vector<std::string> arguments{std::string(command), "-std=" + request.standard, "--cppl-json"};
    arguments.insert(arguments.end(), request.options.begin(), request.options.end());
    // Absolute, so no name a file can have is read as an option.
    arguments.push_back(source);
    ProcessOptions limits;
    limits.timeout = request.timeout;
    limits.output_limit = kResultsLimit;
    return Run{.result = run_process(compiler.program(), arguments, limits),
               .command = "'" + compiler.program() + " " + std::string(command) + "' on '" + source + "'"};
}

// Why a run gave no document, or empty when it gave one.
std::string unread(const Run& run, json::Value& document) {
    if (run.result.ending != Ending::Exited) {
        return run.command + " " + ending(run.result);
    }
    try {
        document = parse_document(run.result.out);
    } catch (const std::exception&) {
        return run.command + " " + ending(run.result) + " without a document" +
               (run.result.err.empty() ? std::string{} : ": " + first_line(run.result.err));
    }
    return {};
}

} // namespace

Unit check_unit(const Compiler& compiler, const CheckRequest& request, const std::filesystem::path& source) {
    Unit unit;
    unit.source = std::filesystem::absolute(source).lexically_normal().string();

    const Run checked = compile(compiler, request, "check", unit.source);
    unit.failure = unread(checked, unit.results);
    if (!unit.failure.empty()) {
        return unit;
    }
    try {
        check_results(unit.results);
    } catch (const Failure& refused) {
        unit.failure = checked.command + " wrote a document this cppl-dev does not read: " + refused.what();
        return unit;
    }
    // A unit that does not verify has no trust report.
    if (!checked.result.succeeded()) {
        return unit;
    }
    const Run reported = compile(compiler, request, "trust-report", unit.source);
    json::Value report;
    unit.report_failure = unread(reported, report);
    if (unit.report_failure.empty()) {
        try {
            check_report(report);
            unit.trust_report = std::move(report);
        } catch (const Failure& refused) {
            unit.report_failure = reported.command + " wrote a report this cppl-dev does not read: " + refused.what();
        }
    }
    return unit;
}

} // namespace cppl::devtools::lint
