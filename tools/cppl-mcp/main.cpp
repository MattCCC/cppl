#include "cppl/devtools/compiler.hpp"
#include "cppl/devtools/mcp.hpp"
#include "cppl/devtools/process.hpp"

#include <exception>
#include <filesystem>
#include <iostream>
#include <string>
#include <string_view>

namespace {

constexpr int kError = 2;

constexpr std::string_view kHelp = R"(Usage: cppl-mcp --workspace=<directory> [options]

A Model Context Protocol server that offers a coding agent the C++L compiler's
checks, explanations, reports and formatting over one workspace. It speaks the
protocol on standard input and output and is started by an MCP client.

Options:
  --workspace=<directory>   The only directory whose sources it compiles.
  --docs=<directory>        C++L's docs/, to let the agent search them.
  --cppl=<path>             The compiler to run (default: 'cppl' on PATH).
  -h, --help                Print this help.
  -v, --version             Print the version.

Use it with workspaces you trust: compiling a source reads what it includes.
)";

int usage(const std::string& problem) {
    std::cerr << "cppl-mcp: " << problem << "\nTry 'cppl-mcp --help'.\n";
    return kError;
}

// The value of `--name=<value>`, empty when the argument is another.
std::string value_of(std::string_view argument, std::string_view name) {
    return std::string(argument.starts_with(name) ? argument.substr(name.size()) : std::string_view());
}

int run(int argc, char** argv) {
    namespace dev = cppl::devtools;
    std::string workspace;
    std::string documents;
    std::string compiler = "cppl";
    for (int index = 1; index < argc; ++index) {
        const std::string argument = argv[index];
        if (argument == "-h" || argument == "--help") {
            std::cout << kHelp;
            return 0;
        }
        if (argument == "-v" || argument == "--version") {
            std::cout << "cppl-mcp " CPPL_VERSION "\n";
            return 0;
        }
        if (const std::string given = value_of(argument, "--workspace="); !given.empty()) {
            workspace = given;
        } else if (const std::string docs = value_of(argument, "--docs="); !docs.empty()) {
            documents = docs;
        } else if (const std::string path = value_of(argument, "--cppl="); !path.empty()) {
            compiler = path;
        } else {
            return usage("unknown argument '" + argument + "'");
        }
    }
    if (workspace.empty()) {
        return usage("--workspace=<directory> is missing");
    }
    if (compiler.contains('/')) {
        compiler = std::filesystem::absolute(compiler).string();
    }
    dev::forward_interrupts();
    dev::McpServer server(dev::Compiler(compiler), workspace, documents, CPPL_VERSION);
    std::filesystem::current_path(workspace); // so diagnostics and relative build paths are the workspace's
    server.serve(std::cin, std::cout);
    return std::cout ? 0 : kError;
}

} // namespace

int main(int argc, char** argv) {
    try {
        return run(argc, argv);
    } catch (const std::exception& error) {
        std::cerr << "cppl-mcp: " << error.what() << '\n';
    } catch (...) {
        std::cerr << "cppl-mcp: unknown internal error\n";
    }
    return kError;
}
