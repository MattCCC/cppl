#include "cppl/devtools/compiler.hpp"
#include "cppl/devtools/doctor.hpp"
#include "cppl/devtools/files.hpp"
#include "cppl/devtools/lint.hpp"
#include "cppl/devtools/lint_check.hpp"
#include "cppl/devtools/process.hpp"
#include "cppl/devtools/report.hpp"
#include "cppl/devtools/reproduce.hpp"
#include "cppl/devtools/skills.hpp"
#include "cppl/devtools/snapshot.hpp"
#include "cppl/json/json.hpp"

#include <algorithm>
#include <array>
#include <charconv>
#include <chrono>
#include <cstddef>
#include <exception>
#include <filesystem>
#include <iostream>
#include <limits>
#include <optional>
#include <span>
#include <string>
#include <string_view>
#include <system_error>
#include <vector>

namespace {

namespace dev = cppl::devtools;

// Options a command takes beyond --help and --version.
constexpr unsigned kNone = 0;
constexpr unsigned kCompiler = 1U << 0U;
constexpr unsigned kMatrix = 1U << 1U;
constexpr unsigned kStandard = 1U << 2U;
constexpr unsigned kFrom = 1U << 3U;
// --format, --config, --max-warnings, --timeout and compiler options after --.
constexpr unsigned kLint = 1U << 4U;

// A command that takes one argument or more.
constexpr std::size_t kOneOrMore = std::numeric_limits<std::size_t>::max();

constexpr int kReview = 1;
constexpr int kError = 2;

constexpr std::string_view kHelp =
    R"(Usage: cppl-dev <command> [arguments]

CPPL utilities for projects that use C++L. Each writes JSON to standard output.

Trust reports, as 'cppl --cppl-emit-trust-report=<file>' writes them:
  summary <report>                       Summarize one report.
  diff <before> <after>                  Compare two reports, record by record.
  badge <report>                         Write an SVG badge of a report's counts.
  snapshot <manifest> <output>           Keep the reports of several units in a file.
  snapshot-summary <snapshot>            Summarize each unit of a snapshot.
  snapshot-diff <before> <after>         Compare two snapshots, unit by unit.

The installation:
  doctor [--matrix]                      Check that the compiler accepts a kept
                                         contract and refuses a broken one, with
                                         --matrix in C++17, C++20, C++23 and C++26.

A bug report:
  reproduce <source> <directory>         Write the source, what 'cppl explain' says
                                         of it and the compiler's identity into a
                                         new directory.
  minimize <source> <directory> <name>   The same, for the fewest lines found that
                                         leave the obligation <name> unresolved for
                                         the same reason.

Linting, from what 'cppl check' and 'cppl trust-report' record of each source:
  lint <source>... [-- <compiler options>]
                                         Report findings with stable codes; exits 1
                                         when there is an error or the warnings
                                         exceed the budget.
    --format=text|json|sarif             How to write them (default: text).
    --config=<file>                      Levels, budget and suppressions (default:
                                         cppl-lint.json in this directory, if any).
    --max-warnings=<n>                   The most warnings that still pass.
    --timeout=<seconds>                  For each compile (default: 300).

Agent skills (skills/README.md of a CPPL source tree), for 'codex' or 'claude':
  skills install <project> <client>      Put the skills of --from into a project.
  skills update <project> <client>       Replace them, unless they were changed.
  skills uninstall <project> <client>    Remove them, unless they were changed.

Options:
  --from=<directory>                     The skills to install, from the release
                                         that matches the compiler.
  --std=<standard>                       c++17, c++20, c++23 or c++26 (default: c++20), for
                                         the commands of a bug report.
  --cppl=<path>                          The compiler to run (default: 'cppl' on PATH).
  -h, --help                             Print this help.
  -v, --version                          Print the version.

Exits 0 on success, 1 if a comparison found something to review or the compiler
failed a check, and 2 if the
command line is wrong or the command could not be carried out.
)";

struct Request {
    std::vector<std::string> arguments;
    unsigned options = kNone;
    std::string compiler = "cppl";
    std::string standard = "c++20";
    std::string from;
    std::string format = "text";
    std::string config;
    std::optional<std::size_t> max_warnings;
    std::chrono::seconds timeout{300};
    std::vector<std::string> compiler_options;
};

void print(const cppl::json::Value& value) {
    std::cout << dev::indented(value) << "\n";
}

int summary(const Request& request) {
    print(dev::summarize(dev::load_report(request.arguments[0])));
    return 0;
}

int diff(const Request& request) {
    const dev::Comparison comparison =
        dev::compare(dev::load_report(request.arguments[0]), dev::load_report(request.arguments[1]));
    print(comparison.details);
    return comparison.review_required ? kReview : 0;
}

int badge(const Request& request) {
    std::cout << dev::badge(dev::load_report(request.arguments[0]));
    return 0;
}

int snapshot(const Request& request) {
    const cppl::json::Value captured = dev::capture_snapshot(request.arguments[0]);
    dev::write_new(request.arguments[1], captured.dump() + "\n");
    print(dev::summarize_snapshot(captured));
    return 0;
}

int snapshot_summary(const Request& request) {
    print(dev::summarize_snapshot(dev::load_snapshot(request.arguments[0])));
    return 0;
}

int snapshot_diff(const Request& request) {
    const dev::SnapshotComparison comparison =
        dev::compare_snapshots(dev::load_snapshot(request.arguments[0]), dev::load_snapshot(request.arguments[1]));
    print(comparison.details);
    return comparison.review_required ? kReview : 0;
}

int doctor(const Request& request) {
    const std::span<const std::string_view> all = dev::kStandards;
    const dev::Diagnosis diagnosis =
        dev::diagnose(dev::Compiler(request.compiler), (request.options & kMatrix) != 0 ? all : all.subspan(1, 1));
    print(diagnosis.details);
    return diagnosis.healthy ? 0 : kReview;
}

int reproduce(const Request& request) {
    print(
        dev::reproduce(dev::Compiler(request.compiler), request.standard, request.arguments[0], request.arguments[1]));
    return 0;
}

int minimize(const Request& request) {
    print(dev::minimize(dev::Compiler(request.compiler), request.standard, request.arguments[0], request.arguments[1],
                        request.arguments[2]));
    return 0;
}

int skills(const Request& request) {
    const std::string& operation = request.arguments[0];
    const std::string& project = request.arguments[1];
    const std::string& name = request.arguments[2];
    if (name != "codex" && name != "claude") {
        throw dev::Failure("unknown client '" + name + "': 'codex' or 'claude'");
    }
    const dev::SkillsClient client = name == "codex" ? dev::SkillsClient::Codex : dev::SkillsClient::Claude;
    if (operation == "uninstall") {
        print(dev::uninstall_skills(project, client));
        return 0;
    }
    if (operation != "install" && operation != "update") {
        throw dev::Failure("unknown operation '" + operation + "': 'install', 'update' or 'uninstall'");
    }
    if (request.from.empty()) {
        throw dev::Failure("'skills " + operation + "' needs --from=<directory>");
    }
    print(operation == "install" ? dev::install_skills(project, client, request.from)
                                 : dev::update_skills(project, client, request.from));
    return 0;
}

int lint(const Request& request) {
    namespace lint = dev::lint;
    const std::optional<lint::Format> format = lint::parse_format(request.format);
    if (!format.has_value()) {
        throw dev::Failure("unknown format '" + request.format + "': 'text', 'json' or 'sarif'");
    }
    const std::filesystem::path root = std::filesystem::current_path();
    lint::Config config;
    std::error_code error;
    if (!request.config.empty()) {
        config = lint::load_config(request.config);
    } else if (std::filesystem::is_regular_file(root / "cppl-lint.json", error)) {
        config = lint::load_config(root / "cppl-lint.json");
    }
    if (request.max_warnings.has_value()) {
        config.max_warnings = request.max_warnings;
    }
    for (const std::string& source : request.arguments) {
        if (!std::filesystem::is_regular_file(source, error)) {
            throw dev::Failure("'" + source + "' is not a file");
        }
    }

    const dev::Compiler compiler(request.compiler);
    const lint::CheckRequest check{
        .standard = request.standard, .options = request.compiler_options, .timeout = request.timeout};
    std::vector<lint::Unit> units;
    units.reserve(request.arguments.size());
    for (const std::string& source : request.arguments) {
        units.push_back(lint::check_unit(compiler, check, source));
    }
    const lint::Outcome outcome = lint::lint(units, config, root);
    switch (*format) {
        case lint::Format::Text:
            std::cout << lint::render_text(outcome, root);
            break;
        case lint::Format::Json:
            print(lint::render_json(outcome, root));
            break;
        case lint::Format::Sarif:
            print(lint::render_sarif(outcome, root, CPPL_VERSION));
            break;
    }
    return outcome.exit_status();
}

// A whole number from `text`, in [low, high].
std::optional<std::size_t> whole_number(std::string_view text, std::size_t low, std::size_t high) {
    std::size_t value = 0;
    const auto [end, problem] = std::from_chars(text.data(), text.data() + text.size(), value);
    if (problem != std::errc{} || end != text.data() + text.size() || value < low || value > high) {
        return std::nullopt;
    }
    return value;
}

struct Command {
    std::string_view name;
    std::size_t arguments;
    unsigned options;
    int (*run)(const Request&);
};

constexpr std::array kCommands = {
    Command{"summary", 1, kNone, summary},
    Command{"diff", 2, kNone, diff},
    Command{"badge", 1, kNone, badge},
    Command{"snapshot", 2, kNone, snapshot},
    Command{"snapshot-summary", 1, kNone, snapshot_summary},
    Command{"snapshot-diff", 2, kNone, snapshot_diff},
    Command{"doctor", 0, kCompiler | kMatrix, doctor},
    Command{"reproduce", 2, kCompiler | kStandard, reproduce},
    Command{"minimize", 3, kCompiler | kStandard, minimize},
    Command{"skills", 3, kFrom, skills},
    Command{"lint", kOneOrMore, kCompiler | kStandard | kLint, lint},
};

int usage(const std::string& problem) {
    std::cerr << "cppl-dev: " << problem << "\nTry 'cppl-dev --help'.\n";
    return kError;
}

int run(int argc, char** argv) {
    Request request;
    for (int index = 1; index < argc; ++index) {
        const std::string argument = argv[index];
        if (argument == "-h" || argument == "--help") {
            std::cout << kHelp;
            return 0;
        }
        if (argument == "-v" || argument == "--version") {
            std::cout << "cppl-dev " CPPL_VERSION "\n";
            return 0;
        }
        constexpr std::string_view kCompilerOption = "--cppl=";
        constexpr std::string_view kStandardOption = "--std=";
        constexpr std::string_view kFromOption = "--from=";
        constexpr std::string_view kFormatOption = "--format=";
        constexpr std::string_view kConfigOption = "--config=";
        constexpr std::string_view kBudgetOption = "--max-warnings=";
        constexpr std::string_view kTimeoutOption = "--timeout=";
        constexpr std::size_t kMaxBudget = 1'000'000'000;
        constexpr std::size_t kMaxTimeout = 86'400;
        if (argument == "--") {
            // What follows is the compiler's, as a build would pass it.
            for (++index; index < argc; ++index) {
                request.compiler_options.emplace_back(argv[index]);
            }
            request.options |= kLint;
        } else if (argument.starts_with(kFormatOption)) {
            request.format = argument.substr(kFormatOption.size());
            request.options |= kLint;
        } else if (argument.starts_with(kConfigOption) && argument.size() > kConfigOption.size()) {
            request.config = argument.substr(kConfigOption.size());
            request.options |= kLint;
        } else if (argument.starts_with(kBudgetOption)) {
            request.max_warnings = whole_number(std::string_view(argument).substr(kBudgetOption.size()), 0, kMaxBudget);
            if (!request.max_warnings.has_value()) {
                return usage("'--max-warnings' takes a whole number from 0");
            }
            request.options |= kLint;
        } else if (argument.starts_with(kTimeoutOption)) {
            const std::optional<std::size_t> seconds =
                whole_number(std::string_view(argument).substr(kTimeoutOption.size()), 1, kMaxTimeout);
            if (!seconds.has_value()) {
                return usage("'--timeout' takes a whole number of seconds from 1 to 86400");
            }
            request.timeout = std::chrono::seconds(static_cast<std::chrono::seconds::rep>(*seconds));
            request.options |= kLint;
        } else if (argument.starts_with(kCompilerOption) && argument.size() > kCompilerOption.size()) {
            request.compiler = argument.substr(kCompilerOption.size());
            request.options |= kCompiler;
        } else if (argument.starts_with(kStandardOption)) {
            request.standard = argument.substr(kStandardOption.size());
            request.options |= kStandard;
            if (std::ranges::find(dev::kStandards, request.standard) == dev::kStandards.end()) {
                return usage("unknown standard '" + request.standard + "'");
            }
        } else if (argument.starts_with(kFromOption)) {
            request.from = argument.substr(kFromOption.size());
            request.options |= kFrom;
        } else if (argument == "--matrix") {
            request.options |= kMatrix;
        } else if (argument.starts_with("-")) {
            return usage("unknown option '" + argument + "'");
        } else {
            request.arguments.push_back(argument);
        }
    }
    if (request.arguments.empty()) {
        return usage("no command");
    }
    const std::string name = request.arguments.front();
    request.arguments.erase(request.arguments.begin());
    const auto* command = std::ranges::find(kCommands, name, &Command::name);
    if (command == kCommands.end()) {
        return usage("unknown command '" + name + "'");
    }
    if (command->arguments == kOneOrMore) {
        if (request.arguments.empty()) {
            return usage("'" + name + "' takes one argument or more");
        }
    } else if (request.arguments.size() != command->arguments) {
        return usage("'" + name + "' takes " + std::to_string(command->arguments) + " argument" +
                     (command->arguments == 1 ? "" : "s"));
    }
    if ((request.options & ~command->options) != 0) {
        return usage("'" + name + "' does not take an option given");
    }
    return command->run(request);
}

} // namespace

int main(int argc, char** argv) {
    try {
        dev::forward_interrupts();
        return run(argc, argv);
    } catch (const std::exception& error) {
        std::cerr << "cppl-dev: " << error.what() << '\n';
    } catch (...) {
        std::cerr << "cppl-dev: unknown internal error\n";
    }
    return kError;
}
