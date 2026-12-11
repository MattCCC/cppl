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
#include <vector>

namespace cppl::driver::detail {

// The first argument the Clang driver reads as a response file, if any.
[[nodiscard]] std::optional<std::string> response_file(const Options& options);

// How many arguments the option at `index` spans with its values.
[[nodiscard]] std::size_t option_span(const Options& options, std::size_t index);

// The command line without its inputs and the options that select an output.
[[nodiscard]] std::vector<std::string> base_arguments(const Options& options);

// The options that have the preprocessing of `input` write the dependency file
// the build asked for, where Clang would write it.
[[nodiscard]] std::vector<std::string> dependency_output(const Options& options, const Input& input);

// The command the C++ compiler runs, each verified unit replaced by its
// runtime program.
[[nodiscard]] std::vector<std::string> compile_arguments(const Options& options,
                                                         const std::map<std::size_t, std::string>& replacements);

// Makes a command that verifies and writes nothing of the command `cppl check`,
// `cppl prove` or `cppl explain` was given: the build's own, with every option
// that names a file the compile would write left out, and `-fsyntax-only` and
// `-Qunused-arguments` put first, so Clang checks every unit, the runtime
// programs included, and an option only a link or an output reads is not
// reported unused. Nothing is changed for `cppl build`. The reason the command
// cannot be run that way, when it cannot: it compiles nothing, or it names a
// file C++L would write.
[[nodiscard]] std::optional<std::string> restrict_to_verification(Options& options);

} // namespace cppl::driver::detail
