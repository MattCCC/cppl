#pragma once

#include "cppl/driver/memory_safety.hpp"

#include <cstddef>
#include <cstdint>
#include <optional>
#include <string>
#include <string_view>
#include <vector>

namespace cppl::driver {

// What a command asks of `cppl`: the word its first argument is, or nothing,
// which is `build` (docs/DEVELOPER_GUIDE.md, "The cppl command").
enum class Command : std::uint8_t {
    // Verify every unit and compile the program, exactly as `cppl` without a
    // command does.
    Build,
    // Verify every unit and have Clang check the whole command, writing
    // nothing: no object, no program, no dependency file.
    Check,
    // As `check`, and report what became of every obligation.
    Prove,
    // As `check`, and explain each obligation that is not proven, or the one
    // `--cppl-obligation=` names: its goal, its hypotheses, why the kernel did
    // not accept it, and a counterexample when one was found.
    Explain,
    // As `check`, and print what the results rest on: the trust report, as text
    // or, with `--json`, as the JSON document. Nothing is reported unless
    // everything is verified (TRUST.md 36.2).
    TrustReport,
};

// The word that selects `command`.
[[nodiscard]] const char* describe(Command command);

// The language Clang's driver compiles an input in, as it selects it: an
// explicit `-x` before the input, else the input's name, which `-ObjC` and
// `-ObjC++` override (RFC 0032 CLI-001).
enum class Language : std::uint8_t {
    Cpp,
    // Objective-C++: `.mm`, `.M`, `-x objective-c++` or `-ObjC++`. Verified
    // C++ regions in it obey the rules of C++ ones (RFC 0032 CLI-011).
    ObjectiveCpp,
    // A language CPPL does not verify, selected for an input whose name says
    // C++ or Objective-C++: `-x c`, `-ObjC`, `-x cuda`. Such an input is
    // compiled as Clang selects and refused if it holds C++L constructs, never
    // read as C++ (RFC 0032 CLI-001).
    Unsupported,
};

struct Input {
    std::string path;
    std::size_t argument_index = 0; // position in Options::arguments
    bool is_header = false;
    Language language = Language::Cpp;
    // The `-x` value Clang reads the input as: `c++`, `objective-c++-header`,
    // or for an unsupported language the one selected for it, such as `c`.
    std::string type = "c++";
    // What selected the language other than the input's name: `-x c`,
    // `-ObjC++`. Empty when the name did.
    std::string selected_by;
    // The `-x` value in effect where the input stands, or empty when none is
    // (`-x none`, or no `-x` before it).
    std::string explicit_type;
};

// The `-x` value naming `language` for text already preprocessed, which is how
// a unit's analysis and runtime program are handed to Clang (RFC 0032
// CLI-008): `c++-cpp-output` or `objective-c++-cpp-output`.
[[nodiscard]] const char* preprocessed_type(Language language);

// Whether Clang reads `input` in a language whose `@` words are Objective-C's:
// Objective-C++, or Objective-C selected for it, as `-x objective-c` or `-ObjC`
// select it (RFC 0032 CLI-001).
[[nodiscard]] bool reads_objective_c(const Input& input);

// The `-x` value naming `language` for source text: `c++` or `objective-c++`.
// What a question about the mode a unit is compiled in is asked in.
[[nodiscard]] const char* source_type(Language language);

// The command line, split into what CPPL consumes and what Clang receives.
//
// Everything CPPL does not own is preserved in order and handed to Clang
// unchanged: include paths, defines, warnings, target flags, optimization,
// linker arguments (ARCHITECTURE.md 80). An option for a dependency file is the
// one exception: in each spelling Clang's driver reads as `-MD`, `-MMD` or one
// of them with `-MF`, it stands here as those.
struct Options {
    std::vector<std::string> arguments;
    // Whether each argument is a value of the option before it, as Clang's
    // driver reads the command line (`separate_values`): never an input and
    // never an option of its own, and never parted from its option.
    std::vector<bool> option_value;
    std::vector<Input> inputs;
    // The position in `arguments` of every input, whatever it is -- a source
    // CPPL reads, another source, an object, a library -- in order: each
    // argument that is neither an option nor an option's value.
    std::vector<std::size_t> positional;
    // The `-x` value in force at each of them, in the same order: empty where
    // none is, and Clang goes by the input's name.
    std::vector<std::string> positional_type;
    std::string clang;
    bool trust_report = false;
    // `--json` after check, prove, explain or trust-report. A build gives the
    // word to Clang.
    bool json_diagnostics = false;
    // `--coverage` after check: print the law coverage of every unit it
    // verifies, as text, or with `--json` as the `cppl-coverage-1` document in
    // place of the diagnostics one (docs/DEVELOPER_GUIDE.md, "Law coverage").
    // After any other command the word is Clang's own `--coverage`.
    bool coverage = false;
    // Where to write the trust report as a JSON document, for tools rather
    // than people (TRUST.md 36, Annex C). Empty means none.
    std::string emit_trust_report;
    // Where to write the runtime program for inspection. Observability only:
    // it changes nothing about what is compiled.
    std::string emit_projection;
    // Where to write this unit's verification interface: the contracts it
    // proved, for other units to use (SPEC.md TUBOUND-002). Empty means none.
    std::string emit_interface;
    // Where to write the proof evidence of this unit: what the kernel accepted,
    // for `cppl-recheck` to check again with the kernel alone (SPEC.md FFI-003,
    // TRUST.md "Independent rechecking"). Empty means none.
    std::string emit_evidence;
    // Where to write the erased form of the one header the command names, for
    // C, Objective-C, C++ and Objective-C++ consumers that do not use C++L
    // (SPEC.md TU-005). Empty means none. Given, the command erases that header
    // and compiles nothing.
    std::string emit_erased_header;
    // Verification interfaces of other units whose contracts this compile may
    // use, each validated before any of it is believed (SPEC.md TUBOUND-003).
    std::vector<std::string> import_interfaces;
    Command command = Command::Build;
    // The obligation `cppl explain` explains, by the identity its diagnostic
    // names (`obligation 0123456789abcdef`). Empty means each one not proven.
    std::string obligation;
    // A directory of answers earlier proof searches found, which this compile
    // offers its searches as candidates for the kernel to check, and to which
    // it adds the answers it finds (TRUST.md 32.4). Empty means none.
    std::string proof_cache;
    // Published evidence bytes in a directory. Zero leaves it unbounded.
    std::uintmax_t proof_cache_limit = 0;
    // Alternative to a directory. Zero disables the command-local store.
    std::size_t proof_cache_memory = 0;
    // Where to write how the proof cache was used. Empty means nowhere.
    std::string proof_cache_stats;
    // The memory safety policy `--cppl-profile=` selects (RFC 0031 MSP-001):
    // the strongest one given, which no weaker one given before or after it
    // weakens (MSP-043). Each one given is kept, in order, for the report.
    // `Ordinary` when none is given, and then nothing about the compile
    // changes (MSP-004).
    Policy profile = Policy::Ordinary;
    std::vector<Policy> profile_requests;
    bool help = false;              // print the help of `command`, and stop
    bool version = false;           // print what verification results are bound to, and stop
    bool passthrough = false;       // the command does not compile anything
    bool explicit_language = false; // -x was given, in any spelling
    bool compile_only = false;      // -c, -S or -fsyntax-only: nothing is linked
    std::string output;             // the last -o's value, or empty
    std::string standard;           // the selected standard (`selected_standard`)
    std::vector<std::string> errors;
};

[[nodiscard]] Options parse(int argc, const char* const* argv);

[[nodiscard]] bool is_source_path(std::string_view path);
[[nodiscard]] bool is_header_path(std::string_view path);

// Whether Clang reads a file of this name as Objective-C++ source: `.mm` or
// `.M` (RFC 0032 CLI-001).
[[nodiscard]] bool is_objective_cpp_path(std::string_view path);

// The language `argument` selects for the inputs after it when it is a `-x`
// with its value joined (`-xc++`, `--language=c++`): the value, `none`
// included, which ends the selection before it. Nothing for any other
// argument; `-x` and `--language` written apart from their value read it
// from the argument after them (`separate_values`).
[[nodiscard]] std::optional<std::string> joined_language(std::string_view argument);

// How many of the arguments after `argument` Clang's driver reads as its
// values when `argument` stands where an option may: 1 for `-o` or
// `--include-directory`, 3 for `-sectcreate`, 0 for a flag, an option with its
// value joined (`-Ifoo`, `--config=x`) or an input. Taken from the option table
// of Clang 22, whose libclang makes the analysis and refuses an option it does
// not know. Every argument list CPPL hands on is cut only between one option
// with its values and the next, so no option takes another's argument as its
// value in one command and not in another (SPEC.md ARITH-014).
[[nodiscard]] std::size_t separate_values(std::string_view argument);

// An option that `-Wp,` or `-Xpreprocessor` hands to the compiler proper.
struct HandedOption {
    std::string option;
    std::string written; // what hands it on, as the command has it
};

// Everything the two hand on. Clang's driver gives it to the entire compile of a
// source, whatever it is, and none of it to the compile of preprocessed text.
struct HandedOptions {
    // The options of the preprocessor and of header search, with their values:
    // all they do is done once the source is preprocessed.
    std::vector<std::string> preprocessing;
    // The first of any other kind. The program may depend on it.
    std::optional<HandedOption> other;
};

[[nodiscard]] HandedOptions handed_options(const std::vector<std::string>& arguments);

// `arguments` without the options that say how preprocessed text is printed and
// not how the source reads: `-C`, `-P`, `-dD` and their like, given themselves or
// handed on. What CPPL preprocesses to read is printed the way CPPL reads it.
[[nodiscard]] std::vector<std::string> without_printing(const std::vector<std::string>& arguments);

// `arguments` without the options handed on that name the target or choose the
// format of a dependency rule: `-MT name`, `-MP`, `-MV`. A rule that CPPL asks for
// to read is written the way CPPL reads it.
[[nodiscard]] std::vector<std::string> without_handed_rule(const std::vector<std::string>& arguments);

// The C++ standard `arguments` select, as Clang reads them: the value of the
// last `-std=`, `--std=` or `--std`, the one Clang obeys, or empty when none
// does and the driver's default applies. An interface records it as the
// language mode it was verified in (SPEC.md TUBOUND-005).
[[nodiscard]] std::string selected_standard(const std::vector<std::string>& arguments);

// Whether `arguments` ask Clang for no warnings. They ask C++L for none of its
// own then either (SPEC.md WORD-018).
[[nodiscard]] bool silences_warnings(const std::vector<std::string>& arguments);

// Clang's C dialect names, without the -std= prefix. C++ standards must
// never select the C reading of a shared header or a native source.
[[nodiscard]] bool is_c_standard(std::string_view standard);

// The compiler and editor select the same language for an in-memory document.
// An empty type leaves native inputs to Clang.
[[nodiscard]] Input buffer_language(const std::string& path, const std::vector<std::string>& arguments);

} // namespace cppl::driver
