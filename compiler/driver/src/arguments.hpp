#pragma once

// How the build's command line is cut into each command the driver hands on:
// the preprocessing and analysis of one unit, and the compile of the program.
// Every cut falls between one option with all its values and the next, as
// Clang's driver reads them (SPEC.md ARITH-014).
//
// This header is a private implementation detail of cppl_driver.

#include "cppl/driver/options.hpp"

#include <cstddef>
#include <map>
#include <optional>
#include <string>
#include <string_view>
#include <vector>

namespace cppl::driver::detail {

// The first argument the Clang driver reads as a response file, if any.
[[nodiscard]] std::optional<std::string> response_file(const Options& options);

// How many arguments the option at `index` spans with its values.
[[nodiscard]] std::size_t option_span(const Options& options, std::size_t index);

// Whether the command has Clang print each command it runs (`-v`). The commands
// that make the program print so: the preprocessing of each unit, its compile
// and the link.
[[nodiscard]] bool verbose(const Options& options);

// Whether the command writes the module interface of its unit, which the units
// that import the module are compiled from.
[[nodiscard]] bool emits_module_interface(const Options& options);

// The command line without its inputs, the options that select an output, and
// `-v`.
[[nodiscard]] std::vector<std::string> base_arguments(const Options& options);

// The options that have the preprocessing of `input` write the dependency file
// the build asked for, where Clang would write it.
[[nodiscard]] std::vector<std::string> dependency_output(const Options& options, const Input& input);

// The runtime program a verified unit is compiled from.
struct RuntimeProgram {
    std::string path;
    // Whether a contract of the unit is partial because of a loop, which Clang
    // then must not take to end (SPEC.md CORRECT-007).
    bool loops_may_not_end = false;
};

// Those of a command, each by its unit's place in Options::arguments.
using RuntimePrograms = std::map<std::size_t, RuntimeProgram>;

// `arguments`, which name no input, as the compile of a runtime program for
// `target` is given them where nothing is linked: without the options only
// preprocessing reads. The analysis is given these and no others, so an option
// the compile lost would be lost to it too, and what it then resolves is not
// what the driver compiles the source for (COMPAT-ARGS-001).
[[nodiscard]] std::vector<std::string> runtime_arguments(const std::vector<std::string>& arguments,
                                                         std::string_view target);

// The command the C++ compiler runs, each verified unit replaced by its
// runtime program. With `overlay` (`runtime_overlay`) an Objective-C++ unit
// keeps the name it was given, and the overlay reads its runtime program in
// its place. `target` is the triple the units were analyzed for; one list of
// options holds for every unit of a command, so one target does.
[[nodiscard]] std::vector<std::string> compile_arguments(const Options& options, const RuntimePrograms& replacements,
                                                         const std::string& overlay, std::string_view target);

// Preserve the original spelling, include search and diagnostic paths when
// Clang reads scratch copies of source files.
[[nodiscard]] std::optional<std::string> file_overlay(const std::map<std::string, std::string>& files);

// A virtual file system overlay, in the JSON Clang's `-vfsoverlay` reads,
// under which each Objective-C++ unit's path as it was given reads its runtime
// program, `replacements` naming each. Compiled so, the unit's object records
// its source's own path wherever Clang records one, as an Objective-C module
// of the GNU runtimes does, and not a scratch file's: the object is the one
// Clang compiles of the source, and the same on every run (RFC 0032 CLI-010,
// CLI-025). Empty when no Objective-C++ unit is replaced, and nothing when a
// path cannot be made absolute.
[[nodiscard]] std::optional<std::string> runtime_overlay(const Options& options, const RuntimePrograms& replacements);

// Makes a command that verifies and writes nothing of the command `cppl check`,
// `cppl prove`, `cppl explain` or `cppl trust-report` was given: the build's own, with every option
// that names a file the compile would write left out, and `-fsyntax-only` and
// `-Qunused-arguments` put first, so Clang checks every unit, the runtime
// programs included, and an option only a link or an output reads is not
// reported unused. Nothing is changed for `cppl build`. The reason the command
// cannot be run that way, when it cannot: it compiles nothing, or it names a
// file CPPL would write.
[[nodiscard]] std::optional<std::string> restrict_to_verification(Options& options);

} // namespace cppl::driver::detail
