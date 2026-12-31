#include "cppl/lsp/server.hpp"
#include "cppl/lsp/transport.hpp"

#include <exception>
#include <iostream>
#include <string>
#include <string_view>
#include <vector>

#ifdef _WIN32
#include <fcntl.h>
#include <io.h>
#ifndef WIN32_LEAN_AND_MEAN
#define WIN32_LEAN_AND_MEAN
#endif
#ifndef NOMINMAX
#define NOMINMAX
#endif
#include <windows.h>
#endif

namespace {

constexpr std::string_view kHelp =
    R"(Usage: cppl-lsp [options]

The C++L language server. An editor starts it: it reads LSP messages on standard
input and answers on standard output.

Options:
  --clang <path>         Use this Clang driver.
  --clang-arg <flag>     Add a flag to every compile. May be given more than once.
  -h, --help             Print this help.
  -v, --version          Print the version.

Any other option is ignored, so that an editor may pass its own, such as --stdio.
)";

// A minimal command line: cppl-lsp reads LSP JSON-RPC on stdin and writes it
// on stdout, so it takes no positional arguments. `--clang` and `--clang-arg`
// let the editor point the buffer-compile pipeline at a specific Clang and
// forward extra flags (include paths, defines, -std=), mirroring the CLI's
// own `--clang` (cppl::driver::Options::clang). They follow the flags each
// document's build gives it (cppl/lsp/compile_commands.hpp).
struct CommandLine {
    bool help = false;
    bool version = false;
    std::string clang;
    std::vector<std::string> clang_arguments;
};

CommandLine parse_arguments(int argc, char** argv) {
    CommandLine result;
    for (int i = 1; i < argc; ++i) {
        const std::string argument = argv[i];
        if (argument == "-h" || argument == "--help") {
            result.help = true;
        } else if (argument == "-v" || argument == "--version") {
            result.version = true;
        } else if (argument == "--clang" && i + 1 < argc) {
            result.clang = argv[++i];
        } else if (argument == "--clang-arg" && i + 1 < argc) {
            result.clang_arguments.emplace_back(argv[++i]);
        }
        // An unrecognized argument is ignored rather than rejected: the LSP
        // is normally launched by an editor extension, not typed by hand,
        // and refusing to start over an unknown flag would be a worse
        // failure mode than ignoring it.
    }
    return result;
}

int serve(int argc, char** argv) {
    const CommandLine command_line = parse_arguments(argc, argv);
    if (command_line.help) {
        std::cout << kHelp;
        return 0;
    }
    if (command_line.version) {
        std::cout << "cppl-lsp " CPPL_VERSION "\n";
        return 0;
    }

#ifdef _WIN32
    // stdin/stdout must be binary: Windows' default text-mode translation
    // would corrupt the exact byte counts Content-Length promises.
    _setmode(_fileno(stdin), _O_BINARY);
    _setmode(_fileno(stdout), _O_BINARY);

    // A program this server starts is given the standard handles Windows holds
    // for this process. The input one is the editor's message stream, on which
    // the reader thread waits, and Windows serializes the operations on such a
    // handle: a child that only asks what kind of handle it was given, as a C
    // runtime does on start-up, would wait for the editor's next message. The
    // C runtime here already reads the stream as descriptor 0, so the handle
    // children are given becomes the null device; none of them reads anything.
    SECURITY_ATTRIBUTES inheritable{};
    inheritable.nLength = sizeof(inheritable);
    inheritable.bInheritHandle = TRUE;
    const HANDLE nothing = CreateFileA("NUL", GENERIC_READ, FILE_SHARE_READ | FILE_SHARE_WRITE, &inheritable,
                                       OPEN_EXISTING, FILE_ATTRIBUTE_NORMAL, nullptr);
    if (nothing != INVALID_HANDLE_VALUE) {
        static_cast<void>(SetStdHandle(STD_INPUT_HANDLE, nothing));
    }
#endif

    cppl::lsp::Server server(command_line.clang, command_line.clang_arguments);

    // stdout is the JSON-RPC channel exclusively; every diagnostic message
    // this process itself wants to report (malformed input, internal
    // errors) goes to stderr instead (tools/cppl-lsp/README.md, task spec).
    // An editor waits on no compile: each runs in the background, a change's
    // once typing pauses.
    cppl::lsp::TransportOptions options;
    options.background_compiles = true;
    return cppl::lsp::run_transport(server, std::cin, std::cout, std::cerr, options);
}

} // namespace

// An exception that escaped would end the process through std::terminate,
// with no word to the editor about why. 1 is the LSP exit code for a session
// that did not end with shutdown.
int main(int argc, char** argv) {
    try {
        return serve(argc, argv);
    } catch (const std::exception& error) {
        std::cerr << "cppl-lsp: " << error.what() << '\n';
    } catch (...) {
        std::cerr << "cppl-lsp: unknown internal error\n";
    }
    return 1;
}
