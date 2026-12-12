#pragma once

// The target a unit's program is compiled for, as the Clang driver that
// compiles it selects it, so that the analysis the verifier reads is made for
// that target and for no other (TRUST.md TCB-CLANG-006, SPEC.md ARITH-014).
//
// The driver and the libclang the bridge parses with are separate programs. The
// driver may select a target its arguments do not name: from the target prefix
// of its own name (`i686-linux-gnu-clang++`) or from a configuration file it
// reads. libclang sees only the arguments, so left to itself it would resolve
// the unit for the host while the object is compiled for the driver's target,
// and a contract would be proven of integer widths the program does not have.
//
// This header is a private implementation detail of cppl_driver.

#include "cppl/clang/bridge.hpp"
#include "cppl/driver/options.hpp"

#include <cstdint>
#include <expected>
#include <filesystem>
#include <optional>
#include <string>
#include <string_view>
#include <vector>

namespace cppl::driver::detail {

// What the Clang driver writes to its standard output for `arguments`, read
// through `answer`, or nothing when it could not be run, did not succeed, or
// wrote more than an answer to a question can be.
[[nodiscard]] std::optional<std::string> ask_driver(const std::string& clang, const std::vector<std::string>& arguments,
                                                    const std::filesystem::path& answer);

// The C++ language mode the driver compiles in, as its `__cplusplus` and its
// `__STRICT_ANSI__` say: what makes a signed shift's value defined or not
// (SPEC.md 29.4, ARITH-014).
struct LanguageMode {
    // `__cplusplus`: 201703 for C++17, 202002 for C++20, 202302 for C++23.
    std::uint32_t standard = 0;
    // Whether GNU extensions are on: `gnu++20` rather than `c++20`.
    bool gnu = false;

    // The `-std=` value naming the mode: `gnu++20`, `c++17`.
    [[nodiscard]] std::string name() const;
};

// The value a `-dM` dump defines `name` as, or nothing when it defines none.
[[nodiscard]] std::optional<std::string> defined_value(std::string_view dump, std::string_view name);

// The mode a `-dM` dump of a C++ unit shows, or nothing when its `__cplusplus`
// is missing or names no standard Clang selects.
[[nodiscard]] std::optional<LanguageMode> language_of(std::string_view dump);

// `wchar_t` as a `-dM` dump of a C++ unit shows it: `__WCHAR_WIDTH__` bits,
// unsigned where `__WCHAR_UNSIGNED__` is defined. Nothing when the width is
// missing or no integer width.
[[nodiscard]] std::optional<clangbridge::WideCharacter> wide_character_of(std::string_view dump);

// What `clang` predefines for a unit of `language` under `arguments` (`-E -dM`), asked
// without writing the dependency file or database entry they may ask for.
// Fails, saying why, when it cannot be asked, or when anything the arguments
// give redefines `__cplusplus`.
[[nodiscard]] std::expected<std::string, std::string> predefined_macros(const std::string& clang,
                                                                        const std::vector<std::string>& arguments,
                                                                        Language language);

// Asks `clang` which language mode it compiles a unit of `language` in under
// `arguments`.
// Fails, saying why, when it cannot be asked or the answer names no standard,
// or when anything the arguments give redefines `__cplusplus`, which would
// hide the mode Clang compiles in behind another's name.
[[nodiscard]] std::expected<LanguageMode, std::string> language_mode(const std::string& clang,
                                                                     const std::vector<std::string>& arguments,
                                                                     Language language = Language::Cpp);

struct CompileTarget {
    // The target triple the driver selects for the arguments
    // (`-print-target-triple`). The analysis is given it explicitly.
    std::string triple;
    // The triple the driver's compile job runs with (`-print-effective-triple`):
    // what the program's code is generated for, and so what the analysis must
    // have been made for.
    std::string effective;
    // Every configuration file the driver reads for the arguments, in order.
    // The analysis reads exactly these and no default of its own.
    std::vector<std::string> configuration_files;
    // The language mode the driver compiles in. The analysis is given it
    // explicitly, and every operation is given the meaning it has there.
    LanguageMode language;
    // What the driver resolves `wchar_t` to, where it says.
    std::optional<clangbridge::WideCharacter> wide_character;
    // Whether the driver compiles `float` and `double` as the verifier models
    // them (SPEC.md FLOAT-004), before any pragma of the unit is read.
    clangbridge::FloatingTarget floating;
};

// Asks `clang` what it compiles for, and in which language mode, a unit of
// `language` under `arguments`. Fails, saying why, when it cannot be asked or an answer is
// missing or malformed. Arguments that
// compile for several targets at once (more than one `-arch`) never reach it:
// the driver refuses to preprocess under them, and a unit is read only after it
// is preprocessed.
[[nodiscard]] std::expected<CompileTarget, std::string> compile_target(const std::string& clang,
                                                                       const std::vector<std::string>& arguments,
                                                                       Language language);

// The environment variable, when it is set, by which the Clang driver's own
// program edits the arguments it compiles with before it reads them, and which
// libclang, which makes the analysis, never reads: `CCC_OVERRIDE_OPTIONS`.
// Nothing when it is not set.
//
// `CL` and `_CL_` edit them too, in clang-cl mode alone. There the driver
// writes what it preprocesses to its standard output and not to the file it is
// asked to, so no unit is ever read, let alone analysed, in that mode.
[[nodiscard]] std::optional<std::string> argument_editing_environment();

// `arguments` as the analysis is to be given them: without the configuration
// files they name, and followed by an instruction to read no configuration
// file by default, the configuration files the driver reads, as it found them,
// the driver's target triple and its language mode.
[[nodiscard]] std::vector<std::string> analysis_arguments(const std::vector<std::string>& arguments,
                                                          const CompileTarget& target);

} // namespace cppl::driver::detail
