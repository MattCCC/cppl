#include "cppl/devtools/compiler.hpp"
#include "cppl/devtools/doctor.hpp"
#include "cppl/devtools/files.hpp"
#include "cppl/devtools/process.hpp"
#include "cppl/devtools/report.hpp"
#include "cppl/devtools/reproduce.hpp"
#include "cppl/devtools/skills.hpp"
#include "cppl/devtools/snapshot.hpp"
#include "cppl/json/json.hpp"

#include <algorithm>
#include <array>
#include <cstddef>
#include <exception>
#include <iostream>
#include <span>
#include <string>
#include <string_view>
#include <vector>

namespace {

namespace dev = cppl::devtools;

// Options a command takes beyond --help and --version.
constexpr unsigned kNone = 0;
constexpr unsigned kCompiler = 1U << 0U;
constexpr unsigned kMatrix = 1U << 1U;
constexpr unsigned kStandard = 1U << 2U;
constexpr unsigned kFrom = 1U << 3U;

constexpr int kReview = 1;
constexpr int kError = 2;

constexpr std::string_view kHelp =
    R"(Usage: cppl-dev <command> [arguments]

Utilities for projects that use C++L. Each writes JSON to standard output.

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
                                         --matrix in C++17, C++20 and C++23.

A bug report:
  reproduce <source> <directory>         Write the source, what 'cppl explain' says
                                         of it and the compiler's identity into a
                                         new directory.
  minimize <source> <directory> <name>   The same, for the fewest lines found that
                                         leave the obligation <name> unresolved for
                                         the same reason.

Agent skills (skills/README.md of a C++L source tree), for 'codex' or 'claude':
  skills install <project> <client>      Put the skills of --from into a project.
  skills update <project> <client>       Replace them, unless they were changed.
  skills uninstall <project> <client>    Remove them, unless they were changed.

Options:
  --from=<directory>                     The skills to install, from the release
                                         that matches the compiler.
  --std=<standard>                       c++17, c++20 or c++23 (default: c++20), for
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
        if (argument.starts_with(kCompilerOption) && argument.size() > kCompilerOption.size()) {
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
    if (request.arguments.size() != command->arguments) {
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
