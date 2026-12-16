#include "cppl/devtools/benchmark.hpp"
#include "cppl/devtools/compiler.hpp"
#include "cppl/devtools/process.hpp"
#include "cppl/devtools/report.hpp"

#include <charconv>
#include <exception>
#include <iostream>
#include <string>
#include <string_view>
#include <system_error>

namespace {

constexpr int kError = 2;
constexpr int kMaxTrials = 20;

constexpr std::string_view kHelp = R"(Usage: cppl-bench --adapter=<program> --model=<label> --out=<directory>
                  --repo=<directory> --allow-execution [options]

Gives a coding agent small C++L tasks, with and without the C++L skills, and
judges its answers by the compiler and by running them (ai/benchmark/README.md).

  --adapter=<program>   Reads one JSON request on standard input and writes
                        {"body": "...", "tokens": 123} on standard output.
  --model=<label>       Names the model and its settings in the results.
  --out=<directory>     A new directory for the results.
  --repo=<directory>    The C++L source tree that matches the compiler.
  --allow-execution     Required: the adapter, and the programs built from its
                        answers, run as you. Use an isolated machine.
  --trials=<count>      1 to 20 (default: 1).
  --cppl=<path>         The compiler to run (default: 'cppl' on PATH).
  -h, --help            Print this help.
  -v, --version         Print the version.

Exits 0 when the comparison was completed, whatever its result, and 2 otherwise.
)";

int usage(const std::string& problem) {
    std::cerr << "cppl-bench: " << problem << "\nTry 'cppl-bench --help'.\n";
    return kError;
}

// Sets `value` to what follows `name` in the argument. False when the argument
// is another, or nothing follows.
bool read(std::string_view argument, std::string_view name, std::string& value) {
    if (!argument.starts_with(name) || argument.size() == name.size()) {
        return false;
    }
    value = argument.substr(name.size());
    return true;
}

int run(int argc, char** argv) {
    namespace dev = cppl::devtools;
    std::string adapter;
    std::string model;
    std::string output;
    std::string repository;
    std::string trials = "1";
    std::string compiler = "cppl";
    bool allowed = false;
    for (int index = 1; index < argc; ++index) {
        const std::string argument = argv[index];
        if (argument == "-h" || argument == "--help") {
            std::cout << kHelp;
            return 0;
        }
        if (argument == "-v" || argument == "--version") {
            std::cout << "cppl-bench " CPPL_VERSION "\n";
            return 0;
        }
        if (argument == "--allow-execution") {
            allowed = true;
        } else if (!read(argument, "--adapter=", adapter) && !read(argument, "--model=", model) &&
                   !read(argument, "--out=", output) && !read(argument, "--repo=", repository) &&
                   !read(argument, "--trials=", trials) && !read(argument, "--cppl=", compiler)) {
            return usage("unknown argument '" + argument + "'");
        }
    }
    if (adapter.empty() || model.empty() || output.empty() || repository.empty()) {
        return usage("--adapter, --model, --out and --repo are required");
    }
    if (!allowed) {
        return usage("running the adapter and its answers needs --allow-execution");
    }
    int count = 0;
    const auto [end, problem] = std::from_chars(trials.data(), trials.data() + trials.size(), count);
    if (problem != std::errc() || end != trials.data() + trials.size() || count < 1 || count > kMaxTrials) {
        return usage("--trials is a number from 1 to 20");
    }
    dev::forward_interrupts();
    const dev::BenchmarkOptions options{
        .adapter = adapter, .model = model, .output = output, .source_tree = repository, .trials = count};
    std::cout << dev::indented(dev::run_benchmark(dev::Compiler(compiler), options)) << "\n";
    return 0;
}

} // namespace

int main(int argc, char** argv) {
    try {
        return run(argc, argv);
    } catch (const std::exception& error) {
        std::cerr << "cppl-bench: " << error.what() << '\n';
    } catch (...) {
        std::cerr << "cppl-bench: unknown internal error\n";
    }
    return kError;
}
