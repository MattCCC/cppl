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

// What `path` holds, an answer of the Clang driver or a file it reads, or
// nothing when it cannot be read or is longer than either is.
[[nodiscard]] std::optional<std::string> read_answer(const std::filesystem::path& path);

// What `text` expands to in a unit of `language` compiled by `clang` with
// `arguments`, without the blank ends, or nothing when it could not be asked.
[[nodiscard]] std::optional<std::string> expansion_of(const std::string& clang,
                                                      const std::vector<std::string>& arguments, Language language,
                                                      std::string_view text);

// The C++ language mode the driver compiles in, as its `__cplusplus` and its
// `__STRICT_ANSI__` say: what makes a signed shift's value defined or not
// (SPEC.md 29.4, ARITH-014).
struct LanguageMode {
    // `__cplusplus`, including 202302 for C++23 and 202400 for Clang 22 C++26.
    std::uint32_t standard = 0;
    // Whether GNU extensions are on: `gnu++20` rather than `c++20`.
    bool gnu = false;
    // Effective feature state, independent of command-line spelling.
    bool rtti = true;
    bool exceptions = true;
    // For an Objective-C++ unit, the Objective-C semantics it is compiled with
    // (`objective_c_semantics`); empty for a C++ unit.
    std::string objective_c;

    // The `-std=` value naming the mode: `gnu++20`, `c++17`.
    [[nodiscard]] std::string name() const;

    // What evidence established in this mode is bound to, and compared on
    // before any of it is used again (RFC 0032 CLI-020): `name()` for a C++
    // unit, and for an Objective-C++ unit `objective-c++`, `name()` and its
    // Objective-C semantics, so nothing established in one is taken for the
    // other or across runtimes, ARC, blocks, exceptions or weak references.
    // Both languages record disabled RTTI and C++ exceptions independently.
    [[nodiscard]] std::string identity() const;
};

// The Objective-C semantics Clang compiles an Objective-C++ unit with under
// `arguments`: every option of its compile job that sets Objective-C, block or
// exception semantics, in order, the runtime and its version among them
// (`-fobjc-runtime=gnustep-2.0`), as `clang -###` shows the job. Fails, naming
// it, when the runtime is not one this compiler identifies, and when the job
// cannot be asked for or names no runtime, rather than giving a default.
[[nodiscard]] std::expected<std::string, std::string> objective_c_semantics(const std::string& clang,
                                                                            const std::vector<std::string>& arguments);

// The value a `-dM` dump defines `name` as, or nothing when it defines none.
[[nodiscard]] std::optional<std::string> defined_value(std::string_view dump, std::string_view name);

// The mode a `-dM` dump of a C++ unit shows, or nothing when its `__cplusplus`
// is missing or names no standard Clang selects.
[[nodiscard]] std::optional<LanguageMode> language_of(std::string_view dump);

// `wchar_t` as a `-dM` dump of a C++ unit shows it: `__WCHAR_WIDTH__` bits,
// unsigned where `__WCHAR_UNSIGNED__` is defined. Nothing when the width is
// missing or no integer width.
[[nodiscard]] std::optional<clangbridge::WideCharacter> wide_character_of(std::string_view dump);

// The width of `int` as a `-dM` dump shows it (`__INT_WIDTH__`), or 0 when it
// is missing or no width C++ lets `int` have.
[[nodiscard]] std::uint16_t int_width_of(std::string_view dump);

// What `clang` predefines for a unit of `language` under `arguments` (`-E -dM`), asked
// without writing the dependency file or database entry they may ask for.
// Fails, saying why, when it cannot be asked, or when anything the arguments
// give redefines `__cplusplus`.
[[nodiscard]] std::expected<std::string, std::string> predefined_macros(const std::string& clang,
                                                                        const std::vector<std::string>& arguments,
                                                                        Language language);

// What the unit at `path`, read as `type` (`-x`), defines once preprocessed
// under `arguments` (`-E -dM`): the macros its own headers leave defined, which
// a dump of an empty unit does not show. Asked without writing the dependency
// file or database entry the arguments may ask for. Fails, saying why, when it
// cannot be asked, when the unit does not preprocess, and when the unit or its
// arguments define `__cplusplus` anew.
[[nodiscard]] std::expected<std::string, std::string> unit_macros(const std::string& clang,
                                                                  const std::vector<std::string>& arguments,
                                                                  const std::string& type, const std::string& path);

// Asks `clang` which language mode it compiles a unit of `language` in under
// `arguments`, an Objective-C++ unit's Objective-C semantics included.
// Fails, saying why, when it cannot be asked or the answer names no standard,
// or when anything the arguments give redefines `__cplusplus`, which would
// hide the mode Clang compiles in behind another's name.
[[nodiscard]] std::expected<LanguageMode, std::string> language_mode(const std::string& clang,
                                                                     const std::vector<std::string>& arguments,
                                                                     Language language = Language::Cpp);

// The triple alone does not determine the calling convention. Bind the
// interface to the ABI options selected by the actual cc1 job as well.
struct InterfaceTarget {
    std::string triple;
    std::string abi;
};

[[nodiscard]] std::expected<InterfaceTarget, std::string> interface_target(const std::string& clang,
                                                                           const std::vector<std::string>& arguments,
                                                                           Language language,
                                                                           const std::string& selected);

// The option of the compile job for `arguments` under which Clang takes a loop
// to end, or a function to return, that nothing shows to, however the
// arguments spell it: `-ffinite-loops`, or an LLVM option that gives functions
// attributes by name. Nothing where there is none. Fails when the job cannot be
// asked for (SPEC.md CORRECT-007).
[[nodiscard]] std::expected<std::optional<std::string>, std::string> assumed_end_of_loops(
    const std::string& clang, const std::vector<std::string>& arguments, Language language);

// The option of the compile job for `arguments` by which Clang puts calls into
// the functions of the program that their text does not show, of functions the
// program may define, however the arguments spell it: at the entry and the exit
// of each (`-finstrument-functions`, `-pg`, `-fxray-instrument`), or where one
// branches, compares, divides, reads, writes or calls (`-fsanitize-coverage=`).
// Nothing where there is none. Fails when the job cannot be asked for (SPEC.md
// UNSAFE-005).
[[nodiscard]] std::expected<std::optional<std::string>, std::string> inserted_calls(
    const std::string& clang, const std::vector<std::string>& arguments, Language language);

struct CompileTarget {
    // The target triple the driver selects for the arguments
    // (`-print-target-triple`). The analysis is given it explicitly.
    std::string triple;
    // The triple the driver's compile job runs with (including Apple deployment):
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
    // The width of `int`, or 0 where the driver does not say.
    std::uint16_t int_width = 0;
    // Whether the driver compiles `float` and `double` as the verifier models
    // them (SPEC.md FLOAT-004), before any pragma of the unit is read.
    clangbridge::FloatingTarget floating;
};

// The first output line is the release identity shared by verification
// and the build record. Driver configuration lines follow it.
[[nodiscard]] std::string first_line(std::string_view text);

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

// The arguments `unit` is given, as the analysis is to be given them: those the
// runtime program is compiled with (`runtime_arguments`), without the
// configuration files they name, and followed by an instruction to read no
// configuration file by default, the configuration files the driver reads, as
// it found them, the driver's target triple and its language mode.
[[nodiscard]] std::vector<std::string> analysis_arguments(const std::vector<std::string>& unit,
                                                          const CompileTarget& target);

} // namespace cppl::driver::detail
