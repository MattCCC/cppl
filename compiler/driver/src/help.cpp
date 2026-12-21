#include "help.hpp"

#include "cppl/driver/options.hpp"

#include <string_view>

namespace cppl::driver::detail {

namespace {

constexpr std::string_view kOverview =
    R"(Usage: cppl [command] [options] <file>...

The CPPL compiler for C++L: C++ with contracts, laws and proofs checked at
compile time.
It takes the arguments clang++ takes, and those below.

Use -x c for native C, or select a C standard such as -std=c17 on a .c build.
For shared header erasure, select both dialects with e.g. -std=c++20 -std=c17.

Commands:
  build      Verify and compile. The default when no command is given.
  check      Verify, and write nothing.
  prove      Verify, and report how each obligation ended.
  explain    Verify, and take apart each obligation that is not proven.
  trust-report
             Verify, and print what the results rest on.

Options:
  -h, --help                          Print this help, or a command's after its name.
  --version                           Print the versions of Clang and CPPL.
  --cppl-version                      Print what CPPL's results are bound to, its version first.
  --cppl-clang=<path>                 Use this Clang driver.
  --cppl-trust-report                 Print what the results rest on, beside a compile.
  --json                              Print JSON, after check, prove, explain or trust-report.
  --coverage                          Print what each claim covers, after check. Elsewhere
                                      it is Clang's own option.
  --cppl-profile=<name>               Hold the command to a memory safety profile:
                                      memory-safe or memory-safe-strict.
  --cppl-import-interface=<file>      Read another unit's verification interface.
  --cppl-proof-cache=<directory>      Keep found proofs here, and check them again when reused.
  --cppl-proof-cache-limit=<bytes>    Limit the total bytes in published directory entries.
  --cppl-proof-cache-memory=<bytes>   Keep proofs in memory for this invocation only (1 to 67108864).
  --cppl-proof-cache-stats=<file>     Write how the proof cache was used.

Options that write a file beside the compile:
  --cppl-emit-interface=<file>        Verification interface, for units that call this one.
  --cppl-emit-trust-report=<file>     Trust report as JSON.
  --cppl-emit-evidence=<file>         Proof evidence, for cppl-recheck.
  --cppl-emit-projection=<file>       The C++ handed to Clang for analysis.
  --cppl-emit-erased-header=<file>    A shared header without its C++L, compiling nothing.

Clang's options are listed by 'cppl --help-hidden'.

Examples:
  cppl -std=c++20 main.cpp -o main
  cppl check -std=c++20 main.cpp
)";

constexpr std::string_view kCheck =
    R"(Usage: cppl check [options] <file>...

Verifies every translation unit given and writes nothing. Takes the options of
the build: those that name an output are dropped, and those of CPPL that write
a file are refused. Exits 0 only when everything is verified.

Options:
  --json        Print verdicts, goals and diagnostics as JSON.
  --coverage    Print which claims reference, exercise and constrain each
                enumerator, field and verified function; with --json, the
                cppl-coverage-1 document instead of the diagnostics.
  -h, --help    Print this help. 'cppl --help' lists the other options.

Examples:
  cppl check -std=c++20 main.cpp
  cppl check --coverage -std=c++20 main.cpp
)";

constexpr std::string_view kProve =
    R"(Usage: cppl prove [options] <file>...

Verifies like 'cppl check', and prints each law, proof and contract with its
obligations beneath it, one line for each with its status and what it rests on,
then a count. Exits 0 only when everything is verified.

Options:
  --json        Print verdicts, goals and diagnostics as JSON.
  -h, --help    Print this help. 'cppl --help' lists the other options.

Example:
  cppl prove -std=c++20 main.cpp
)";

constexpr std::string_view kExplain =
    R"(Usage: cppl explain [options] <file>...

Verifies like 'cppl check', and takes apart each obligation that is not proven:
its variables, what it assumes and what is to be proven, why the kernel refused
it, and a counterexample when one was found. Exits 0 only when everything is
verified.

Options:
  --cppl-obligation=<id>    Explain only this obligation, proven or not. Its
                            diagnostic names the id.
  --json                    Print structured goals and diagnostics on stdout.
  -h, --help                Print this help. 'cppl --help' lists the other options.

Example:
  cppl explain -std=c++20 main.cpp
)";

constexpr std::string_view kTrustReport =
    R"(Usage: cppl trust-report [options] <file>...

Verifies like 'cppl check', and prints what the results rest on: every proven
claim with the trusted laws, unsafe blocks, library models, runtime validations
and imported contracts it depends on, and every assumption by name. Prints no
report, and fails, unless everything is verified.

Options:
  --json        Print the report as JSON, as --cppl-emit-trust-report writes it.
  -h, --help    Print this help. 'cppl --help' lists the other options.

Example:
  cppl trust-report -std=c++20 main.cpp
)";

} // namespace

std::string_view help_text(Command command) {
    switch (command) {
        case Command::Check:
            return kCheck;
        case Command::Prove:
            return kProve;
        case Command::Explain:
            return kExplain;
        case Command::TrustReport:
            return kTrustReport;
        case Command::Build:
            break;
    }
    return kOverview;
}

} // namespace cppl::driver::detail
