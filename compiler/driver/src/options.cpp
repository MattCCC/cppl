#include "cppl/driver/options.hpp"

#include "cppl/driver/memory_safety.hpp"

#include <algorithm>
#include <array>
#include <charconv>
#include <cstddef>
#include <cstdint>
#include <functional>
#include <optional>
#include <ranges>
#include <string>
#include <string_view>
#include <system_error>
#include <utility>
#include <vector>

namespace cppl::driver {

namespace {

// Every option the driver of Clang 22 (`clang`, `clang++`) reads with its value
// in the argument after it, as its option table states: each `Separate`
// option, and each `JoinedOrSeparate` one written with nothing joined to it,
// in every spelling the driver accepts. Such a value is never an input, and
// never an option of its own: left out where its option stays, it would leave
// the option to take the next argument as its value instead, so that `-o x.o`
// or an option the analysis needs is read as something else in one command
// and not in another (SPEC.md ARITH-014).
constexpr auto kValueOptions = std::to_array<std::string_view>({
    "-A",
    "-B",
    "-D",
    "-F",
    "-G",
    "-I",
    "-L",
    "-MF",
    "-MJ",
    "-MQ",
    "-MT",
    "-T",
    "-U",
    "-V",
    "-Xanalyzer",
    "-Xarch_device",
    "-Xarch_host",
    "-Xassembler",
    "-Xclang",
    "-Xclangas",
    "-Xcuda-fatbinary",
    "-Xcuda-ptxas",
    "-Xlinker",
    "-Xmicrosoft-visualc-tools-root",
    "-Xmicrosoft-visualc-tools-version",
    "-Xmicrosoft-windows-sdk-root",
    "-Xmicrosoft-windows-sdk-version",
    "-Xmicrosoft-windows-sys-root",
    "-Xopenmp-target",
    "-Xpreprocessor",
    "-Zlinker-input",
    "-alias_list",
    "-allowable_client",
    "-arch",
    "-arch_only",
    "-b",
    "-bundle_loader",
    "-ccc-gcc-name",
    "-ccc-install-dir",
    "-client_name",
    "-compatibility_version",
    "-current_version",
    "-cxx-isystem",
    "-darwin-target-variant",
    "-darwin-target-variant-triple",
    "-dependency-dot",
    "-dependency-file",
    "-dsym-dir",
    "-dumpdir",
    "-dylib_file",
    "-dylinker_install_name",
    "-e",
    "-exported_symbols_list",
    "-fdebug-compilation-dir",
    "-fexperimental-openacc-macro-override",
    "-filelist",
    "-fmodule-implementation-of",
    "-fmodules-user-build-path",
    "-fnew-alignment",
    "-force_load",
    "-framework",
    "-ftrapv-handler",
    "-gen-cdb-fragment-path",
    "-hlsl-entry",
    "-iapinotes-modules",
    "-idirafter",
    "-iframework",
    "-iframeworkwithsysroot",
    "-image_base",
    "-imacros",
    "-imultilib",
    "-include",
    "-include-pch",
    "-init",
    "-install_name",
    "-interface-stub-version=",
    "-iprefix",
    "-iquote",
    "-isysroot",
    "-isystem",
    "-isystem-after",
    "-ivfsoverlay",
    "-iwithprefix",
    "-iwithprefixbefore",
    "-iwithsysroot",
    "-l",
    "-lazy_framework",
    "-lazy_library",
    "-meabi",
    "-mllvm",
    "-mmlir",
    "-module-dependency-dir",
    "-mthread-model",
    "-multiply_defined",
    "-multiply_defined_unused",
    "-o",
    "-object-file-name",
    "-pagezero_size",
    "-read_only_relocs",
    "-reexport_framework",
    "-reexport_library",
    "-resource-dir",
    "-rpath",
    "-seg1addr",
    "-seg_addr_table",
    "-seg_addr_table_filename",
    "-segs_read_only_addr",
    "-segs_read_write_addr",
    "-serialize-diagnostics",
    "-specs",
    "-stdlib++-isystem",
    "-sub_library",
    "-sub_umbrella",
    "-target",
    "-u",
    "-umbrella",
    "-undefined",
    "-unexported_symbols_list",
    "-validator-version",
    "-vfsoverlay",
    "-weak_framework",
    "-weak_library",
    "-weak_reference_mismatches",
    "-working-directory",
    "-x",
    "-z",
    "--CLASSPATH",
    "--analyzer-output",
    "--assert",
    "--bootclasspath",
    "--classpath",
    "--config",
    "--define-macro",
    "--dyld-prefix",
    "--encoding",
    "--extdirs",
    "--for-linker",
    "--force-link",
    "--imacros",
    "--include",
    "--include-directory",
    "--include-directory-after",
    "--include-prefix",
    "--include-with-prefix",
    "--include-with-prefix-after",
    "--include-with-prefix-before",
    "--language",
    "--library-directory",
    "--mhwdiv",
    "--no-system-header-prefix",
    "--output",
    "--output-class-directory",
    "--param",
    "--prefix",
    "--print-file-name",
    "--print-prog-name",
    "--resource",
    "--rtlib",
    "--serialize-diagnostics",
    "--specs",
    "--std",
    "--stdlib",
    "--sysroot",
    "--system-header-prefix",
    "--undefine-macro",
    "--vfsoverlay",
});

// The options that read more than one argument after them (`MultiArg`), with
// how many each reads.
struct MultipleValues {
    std::string_view option;
    std::size_t values;
};
constexpr auto kMultipleValueOptions = std::to_array<MultipleValues>({
    {"-sectalign", 3},
    {"-sectcreate", 3},
    {"-sectobjectsymbols", 2},
    {"-segaddr", 2},
    {"-segcreate", 3},
    {"-segprot", 3},
    {"-sectorder", 3},
});

// The options that name what they apply to joined to them and read the
// argument after them as well (`JoinedAndSeparate`): `-Xarch_arm64 -O2`.
constexpr auto kJoinedAndSeparatePrefixes =
    std::to_array<std::string_view>({"-Xarch_", "-Xopenmp-target=", "-Xoffload-linker"});

// The language standard one argument selects with its value joined, as Clang
// accepts it: `-std=c++20` or `--std=c++20`.
std::optional<std::string> joined_standard(std::string_view argument) {
    for (const std::string_view option : {std::string_view("-std="), std::string_view("--std=")}) {
        if (argument.starts_with(option)) {
            return std::string(argument.substr(option.size()));
        }
    }
    return std::nullopt;
}

// The options with which Clang answers a question or stops at preprocessed text:
// it compiles no unit and links nothing. `-v` is none of them. With it Clang
// prints each command it runs, and runs it.
constexpr std::array<std::string_view, 10> kPassthroughOptions = {"-E",
                                                                  "-M",
                                                                  "-MM",
                                                                  "--version",
                                                                  "-###",
                                                                  "-dumpversion",
                                                                  "-dumpmachine",
                                                                  "-print-search-dirs",
                                                                  "-print-prog-name",
                                                                  "-print-file-name"};

bool has_extension(std::string_view path, std::string_view extension) {
    return path.size() > extension.size() && path.ends_with(extension);
}

// The command a first argument selects. Only the first argument is read so,
// and only these exact words: an input of the same name is written as a path,
// `./check`, as it would be after any other first argument.
std::optional<Command> command_named(std::string_view word) {
    for (const Command command :
         {Command::Build, Command::Check, Command::Prove, Command::Explain, Command::TrustReport}) {
        if (word == describe(command)) {
            return command;
        }
    }
    return std::nullopt;
}

// FFI-004, FFI-012. -ObjC and -ObjC++ override the driver's inferred
// input type even for native C, preprocessed text and assembler. They
// leave linker inputs and unrecognized suffixes alone. These spellings
// supplement the C++ and Objective-C++ names already recognized below.
bool overridable_input(std::string_view path) {
    constexpr auto kExtensions = std::to_array<std::string_view>(
        {".c",   ".m",   ".i",   ".ii",   ".mi",  ".mii",   ".cppm", ".cxxm", ".ccm", ".c++m",
         ".cu",  ".cui", ".hip", ".hipi", ".cl",  ".clcpp", ".hlsl", ".s",    ".S",   ".asm",
         ".ll",  ".bc",  ".ast", ".pcm",  ".pch", ".gch",   ".f",    ".F",    ".for", ".FOR",
         ".fpp", ".FPP", ".f90", ".F90",  ".f95", ".F95",   ".f03",  ".F03",  ".f08", ".F08"});
    return std::ranges::any_of(kExtensions, [path](std::string_view ext) { return has_extension(path, ext); });
}

// What Clang's driver compiles an input of this name in, as CPPL sees it,
// given the `-x` value in effect where it stands (empty when none is) and
// whether `-ObjC` or `-ObjC++` was given anywhere, which select a language
// for every input no `-x` selects one for. Nothing for an input CPPL leaves to
// Clang alone: an object, a library, C or Objective-C source by its name, or
// a file of another name compiled in a language CPPL does not verify.
std::optional<Input> classify(std::string_view path, std::size_t index, const std::string& type, bool objective_c,
                              bool objective_cpp) {
    const bool named_header = is_header_path(path);
    const bool named_source = is_source_path(path) || is_objective_cpp_path(path);
    Input input;
    input.path = std::string(path);
    input.argument_index = index;
    input.explicit_type = type;
    if (!type.empty()) {
        input.selected_by = "-x " + type;
        input.type = type;
        if (type == "c++" || type == "c++-header") {
            input.language = Language::Cpp;
            input.is_header = type == "c++-header";
            return input;
        }
        if (type == "objective-c++" || type == "objective-c++-header") {
            input.language = Language::ObjectiveCpp;
            input.is_header = type == "objective-c++-header";
            return input;
        }
        // Another language, for a file whose name says C++: read only to
        // refuse what C++L it holds (RFC 0032 CLI-001).
        if (named_source || named_header) {
            input.language = Language::Unsupported;
            input.is_header = named_header;
            return input;
        }
        return std::nullopt;
    }
    const bool forced_source = (objective_c || objective_cpp) && overridable_input(path);
    if (!named_source && !named_header && !forced_source) {
        return std::nullopt;
    }
    // Both switches select source mode even for a header suffix. Only
    // an explicit -x ...-header (above) can retain header mode with one.
    input.is_header = named_header && !objective_c && !objective_cpp;
    if (objective_c) {
        input.language = Language::Unsupported;
        input.type = "objective-c";
        input.selected_by = "-ObjC";
        return input;
    }
    if (objective_cpp) {
        input.language = Language::ObjectiveCpp;
        input.type = "objective-c++";
        input.selected_by = "-ObjC++";
        return input;
    }
    if (is_objective_cpp_path(path)) {
        input.language = Language::ObjectiveCpp;
        input.type = "objective-c++";
        return input;
    }
    input.language = Language::Cpp;
    input.type = named_header ? "c++-header" : "c++";
    return input;
}

// An obligation's identity as a diagnostic names it: sixteen lowercase
// hexadecimal digits (obligations::ObligationId::text).
bool is_obligation_identity(std::string_view text) {
    constexpr std::size_t kDigits = 16;
    return text.size() == kDigits && std::ranges::all_of(text, [](char character) {
               return (character >= '0' && character <= '9') || (character >= 'a' && character <= 'f');
           });
}

} // namespace

const char* describe(Command command) {
    switch (command) {
        case Command::Build:
            return "build";
        case Command::Check:
            return "check";
        case Command::Prove:
            return "prove";
        case Command::Explain:
            return "explain";
        case Command::TrustReport:
            return "trust-report";
    }
    return "build";
}

bool is_source_path(std::string_view path) {
    // Every extension Clang reads as C++ source, in each spelling it accepts.
    constexpr auto kExtensions = std::to_array<std::string_view>(
        {".cpp", ".CPP", ".cc", ".CC", ".cp", ".cxx", ".CXX", ".c++", ".C++", ".C", ".cppl"});
    return std::ranges::any_of(kExtensions,
                               [path](std::string_view extension) { return has_extension(path, extension); });
}

bool is_header_path(std::string_view path) {
    return has_extension(path, ".h") || has_extension(path, ".H") || has_extension(path, ".hpp") ||
           has_extension(path, ".hh") || has_extension(path, ".hxx");
}

bool is_objective_cpp_path(std::string_view path) {
    return has_extension(path, ".mm") || has_extension(path, ".M");
}

const char* preprocessed_type(Language language) {
    switch (language) {
        case Language::Cpp:
            return "c++-cpp-output";
        case Language::ObjectiveCpp:
            return "objective-c++-cpp-output";
        case Language::Unsupported:
            break;
    }
    // An unsupported input is never projected, so it never has a runtime
    // program to name a language for.
    return "c++-cpp-output";
}

bool reads_objective_c(const Input& input) {
    return input.language == Language::ObjectiveCpp || input.type.starts_with("objective-c");
}

const char* source_type(Language language) {
    return language == Language::ObjectiveCpp ? "objective-c++" : "c++";
}

std::optional<std::string> joined_language(std::string_view argument) {
    if (argument.starts_with("--language=")) {
        return std::string(argument.substr(std::string_view("--language=").size()));
    }
    if (argument.size() > 2 && argument.starts_with("-x")) {
        return std::string(argument.substr(2));
    }
    return std::nullopt;
}

std::size_t separate_values(std::string_view argument) {
    if (std::ranges::find(kValueOptions, argument) != kValueOptions.end()) {
        return 1;
    }
    if (const auto multiple = std::ranges::find(kMultipleValueOptions, argument, &MultipleValues::option);
        multiple != kMultipleValueOptions.end()) {
        return multiple->values;
    }
    if (std::ranges::any_of(kJoinedAndSeparatePrefixes,
                            [argument](std::string_view prefix) { return argument.starts_with(prefix); })) {
        return 1;
    }
    return 0;
}

namespace {

// The values that `-Wp,` holds between its commas, without the empty ones, as
// Clang's driver reads them. None for any other argument.
std::vector<std::string> handed_to_preprocessor(std::string_view argument) {
    constexpr std::string_view kHands = "-Wp,";
    std::vector<std::string> handed;
    if (!argument.starts_with(kHands)) {
        return handed;
    }
    for (const auto value : std::views::split(argument.substr(kHands.size()), ',')) {
        if (!value.empty()) {
            handed.emplace_back(value.begin(), value.end());
        }
    }
    return handed;
}

// What Clang's driver reads an argument as that asks for a dependency file in
// another spelling than `-MD` or `-MMD`. `-Wp,-MD,file`, as the Linux kernel is
// built with, is `-MD -MF file`; after `-MD` the driver drops any other number
// of values. None for any other argument.
std::vector<std::string> dependency_options(std::string_view argument) {
    if (argument == "--write-dependencies") {
        return {"-MD"};
    }
    if (argument == "--write-user-dependencies") {
        return {"-MMD"};
    }
    const std::vector<std::string> handed = handed_to_preprocessor(argument);
    if (handed.empty() || (handed.front() != "-MD" && handed.front() != "-MMD")) {
        return {};
    }
    if (handed.size() == 2) {
        return {handed.front(), "-MF", handed.back()};
    }
    return {handed.front()};
}

// How many of the values handed to the compiler proper an option of the
// preprocessor or of header search takes up, its own name among them, and 0 for
// any other option. The names are listed, and not those of the options that
// change a program, so one that is not known is never taken for harmless.
std::size_t preprocessing_values(std::string_view option) {
    constexpr auto kAlone = std::to_array<std::string_view>(
        {"-undef", "-ftrigraphs", "-fno-trigraphs", "-traditional-cpp", "-H", "-C", "-CC", "-P", "-dD", "-dI", "-MG",
         "-MP", "-MV", "-sys-header-deps", "-nostdinc++", "-nostdsysteminc", "-nobuiltininc", "-v"});
    constexpr auto kBeforeValue = std::to_array<std::string_view>(
        {"-D", "-U", "-I", "-F", "-MT", "-MQ", "-include", "-imacros", "-isystem", "-iquote", "-idirafter",
         "-iframework", "-iframeworkwithsysroot", "-isysroot", "-iwithsysroot", "-iprefix", "-iwithprefix",
         "-iwithprefixbefore", "-cxx-isystem"});
    constexpr auto kJoined =
        std::to_array<std::string_view>({"-D", "-U", "-I", "-F", "-MT", "-MQ", "-isystem", "-iquote", "-idirafter",
                                         "-iframework", "-isysroot", "--embed-dir="});
    if (std::ranges::contains(kBeforeValue, option)) {
        return 2;
    }
    const bool alone =
        std::ranges::contains(kAlone, option) ||
        std::ranges::any_of(kJoined, [option](std::string_view name) { return option.starts_with(name); });
    return alone ? 1 : 0;
}

constexpr std::string_view kHandsNext = "-Xpreprocessor";

// A word handed to the compiler proper, and which argument hands it on.
struct HandedWord {
    std::string text;
    std::size_t argument = 0;
};

// All that a command hands on. The driver makes one list of it, in the order of
// the command, so one argument may hold an option and the next one its value.
std::vector<HandedWord> handed_words(const std::vector<std::string>& arguments) {
    std::vector<HandedWord> handed;
    for (std::size_t index = 0; index < arguments.size(); index += 1 + separate_values(arguments[index])) {
        const std::string& argument = arguments[index];
        if (argument == "--") {
            break; // only inputs follow
        }
        if (argument == kHandsNext && index + 1 < arguments.size()) {
            handed.push_back({arguments[index + 1], index});
        } else if (dependency_options(argument).empty()) {
            for (std::string& value : handed_to_preprocessor(argument)) {
                handed.push_back({std::move(value), index});
            }
        }
    }
    return handed;
}

// `arguments` without the options handed on that `dropped` tells, each with its
// value. What is left of an argument that hands on several is handed on word by
// word, in the same order.
std::vector<std::string> without_handed(const std::vector<std::string>& arguments, const auto& dropped) {
    const std::vector<HandedWord> handed = handed_words(arguments);
    std::vector<bool> kept(handed.size(), true);
    for (std::size_t index = 0; index < handed.size();) {
        const bool drops = dropped(std::string_view(handed[index].text));
        const std::size_t words = std::max<std::size_t>(preprocessing_values(handed[index].text), 1);
        for (const std::size_t end = std::min(handed.size(), index + words); index < end; ++index) {
            kept[index] = !drops;
        }
    }
    if (std::ranges::all_of(kept, std::identity{})) {
        return arguments;
    }
    std::vector<std::string> left;
    std::size_t word = 0;
    for (std::size_t index = 0; index < arguments.size(); ++index) {
        if (word == handed.size() || handed[word].argument != index) {
            left.push_back(arguments[index]);
            continue;
        }
        for (; word < handed.size() && handed[word].argument == index; ++word) {
            if (kept[word]) {
                left.emplace_back(kHandsNext);
                left.push_back(handed[word].text);
            }
        }
        index += arguments[index] == kHandsNext ? 1U : 0U;
    }
    return left;
}

// Clang prints the text it preprocessed with its comments, with its directives
// or without the lines that say where the text stands.
constexpr auto kPrinting = std::to_array<std::string_view>(
    {"-C", "-CC", "-P", "-dD", "-dI", "--comments", "--comments-in-macros", "--no-line-commands"});

} // namespace

HandedOptions handed_options(const std::vector<std::string>& arguments) {
    const std::vector<HandedWord> handed = handed_words(arguments);
    HandedOptions read;
    for (std::size_t index = 0; index < handed.size();) {
        const std::size_t values = preprocessing_values(handed[index].text);
        // One that lacks its value takes the next argument of the compile job,
        // which is an option of the driver's own.
        if (values == 0 || values > handed.size() - index) {
            if (!read.other.has_value()) {
                const std::string& written = arguments[handed[index].argument];
                read.other = HandedOption{handed[index].text,
                                          written == kHandsNext ? written + " " + handed[index].text : written};
            }
            ++index;
            continue;
        }
        for (const std::size_t end = index + values; index < end; ++index) {
            read.preprocessing.push_back(handed[index].text);
        }
    }
    return read;
}

std::vector<std::string> without_printing(const std::vector<std::string>& arguments) {
    const auto prints = [](std::string_view option) {
        return std::ranges::contains(kPrinting, option);
    };
    const std::vector<std::string> given = without_handed(arguments, prints);
    std::vector<std::string> kept;
    bool options = true;
    for (std::size_t index = 0; index < given.size();) {
        options = options && given[index] != "--"; // only inputs follow
        const std::size_t end = options ? std::min(given.size(), index + 1 + separate_values(given[index])) : index + 1;
        for (const bool dropped = options && prints(given[index]); index < end; ++index) {
            if (!dropped) {
                kept.push_back(given[index]);
            }
        }
    }
    return kept;
}

std::vector<std::string> without_handed_rule(const std::vector<std::string>& arguments) {
    return without_handed(arguments, [](std::string_view option) {
        return option.starts_with("-MT") || option.starts_with("-MQ") || option == "-MP" || option == "-MV";
    });
}

bool is_c_standard(std::string_view standard) {
    // Clang 22 LangStandards.def, including the deprecated ISO aliases.
    constexpr auto kStandards = std::to_array<std::string_view>({
        "c89",   "c90", "iso9899:1990", "iso9899:199409", "gnu89", "gnu90",
        "c99",   "c9x", "iso9899:1999", "iso9899:199x",   "gnu99", "gnu9x",
        "c11",   "c1x", "iso9899:2011", "iso9899:201x",   "gnu11", "gnu1x",
        "c17",   "c18", "iso9899:2017", "iso9899:2018",   "gnu17", "gnu18",
        "c23",   "c2x", "iso9899:2024", "gnu23",          "gnu2x", "c2y",
        "gnu2y",
    });
    return std::ranges::contains(kStandards, standard);
}

std::string selected_standard(const std::vector<std::string>& arguments) {
    std::string standard;
    for (std::size_t index = 0; index < arguments.size(); ++index) {
        const std::string& argument = arguments[index];
        if (argument == "--std") {
            if (index + 1 < arguments.size()) {
                standard = arguments[index + 1];
            }
            ++index;
            continue;
        }
        // Another option's value is never read as an option of its own.
        if (const std::size_t values = separate_values(argument); values != 0) {
            index += values;
            continue;
        }
        if (std::optional<std::string> joined = joined_standard(argument)) {
            standard = std::move(*joined);
        }
    }
    return standard;
}

bool silences_warnings(const std::vector<std::string>& arguments) {
    return std::ranges::contains(arguments, std::string_view("-w")) ||
           std::ranges::contains(arguments, std::string_view("--no-warnings"));
}

Options parse(int argc, const char* const* argv) {
    Options options;
    options.clang = CPPL_DEFAULT_CLANG;

    int first = 1;
    if (argc > 1) {
        if (const std::optional<Command> command = command_named(argv[1])) {
            options.command = *command;
            first = 2;
        }
    }

    // How many of the arguments still to come are values of the last option.
    std::size_t values_left = 0;
    // The `-x` value in effect, empty when none is, and each input with the
    // one in effect where it stands. `-ObjC` and `-ObjC++` apply wherever
    // they stand, so inputs are classified once every argument is read.
    std::string type;
    std::vector<std::pair<std::size_t, std::string>> typed;
    bool objective_c = false;
    bool objective_cpp = false;
    // Whether `--` was read, after which every argument names an input.
    bool inputs_only = false;
    for (int index = first; index < argc; ++index) {
        std::string argument = argv[index];

        if (argument.starts_with("--cppl-")) {
            if (argument == "--cppl-trust-report") {
                options.trust_report = true;
            } else if (argument == "--cppl-json") {
                // The earlier spelling of `--json`.
                options.json_diagnostics = true;
            } else if (argument == "--cppl-version") {
                options.version = true;
            } else if (argument.starts_with("--cppl-clang=")) {
                options.clang = argument.substr(std::string_view("--cppl-clang=").size());
            } else if (argument.starts_with("--cppl-emit-projection=")) {
                options.emit_projection = argument.substr(std::string_view("--cppl-emit-projection=").size());
            } else if (argument.starts_with("--cppl-emit-interface=")) {
                const std::string path = argument.substr(std::string_view("--cppl-emit-interface=").size());
                if (path.empty()) {
                    options.errors.emplace_back("'--cppl-emit-interface=' names no file");
                } else if (!options.emit_interface.empty()) {
                    options.errors.emplace_back("'--cppl-emit-interface' is given more than once");
                } else {
                    options.emit_interface = path;
                }
            } else if (argument.starts_with("--cppl-emit-trust-report=")) {
                const std::string path = argument.substr(std::string_view("--cppl-emit-trust-report=").size());
                if (path.empty()) {
                    options.errors.emplace_back("'--cppl-emit-trust-report=' names no file");
                } else if (!options.emit_trust_report.empty()) {
                    options.errors.emplace_back("'--cppl-emit-trust-report' is given more than once");
                } else {
                    options.emit_trust_report = path;
                }
            } else if (argument.starts_with("--cppl-emit-evidence=")) {
                const std::string path = argument.substr(std::string_view("--cppl-emit-evidence=").size());
                if (path.empty()) {
                    options.errors.emplace_back("'--cppl-emit-evidence=' names no file");
                } else if (!options.emit_evidence.empty()) {
                    options.errors.emplace_back("'--cppl-emit-evidence' is given more than once");
                } else {
                    options.emit_evidence = path;
                }
            } else if (argument.starts_with("--cppl-emit-erased-header=")) {
                const std::string path = argument.substr(std::string_view("--cppl-emit-erased-header=").size());
                if (path.empty()) {
                    options.errors.emplace_back("'--cppl-emit-erased-header=' names no file");
                } else if (!options.emit_erased_header.empty()) {
                    options.errors.emplace_back("'--cppl-emit-erased-header' is given more than once");
                } else {
                    options.emit_erased_header = path;
                }
            } else if (argument.starts_with("--cppl-obligation=")) {
                const std::string identity = argument.substr(std::string_view("--cppl-obligation=").size());
                if (!is_obligation_identity(identity)) {
                    options.errors.emplace_back("'--cppl-obligation=' names no obligation: an obligation is named by "
                                                "the 16 hexadecimal digits its diagnostic gives");
                } else if (!options.obligation.empty()) {
                    options.errors.emplace_back("'--cppl-obligation' is given more than once");
                } else {
                    options.obligation = identity;
                }
            } else if (argument.starts_with("--cppl-import-interface=")) {
                const std::string path = argument.substr(std::string_view("--cppl-import-interface=").size());
                if (path.empty()) {
                    options.errors.emplace_back("'--cppl-import-interface=' names no file");
                } else {
                    options.import_interfaces.push_back(path);
                }
            } else if (argument.starts_with("--cppl-proof-cache-limit=")) {
                constexpr std::string_view prefix = "--cppl-proof-cache-limit=";
                const std::string_view value = std::string_view(argument).substr(prefix.size());
                std::uintmax_t bytes = 0;
                const auto parsed = std::from_chars(value.data(), value.data() + value.size(), bytes);
                if (parsed.ec != std::errc{} || parsed.ptr != value.data() + value.size() || bytes == 0) {
                    options.errors.emplace_back("'--cppl-proof-cache-limit' needs a positive byte count");
                } else if (options.proof_cache_limit != 0) {
                    options.errors.emplace_back("'--cppl-proof-cache-limit' is given more than once");
                } else {
                    options.proof_cache_limit = bytes;
                }
            } else if (argument.starts_with("--cppl-proof-cache-memory=")) {
                constexpr std::string_view prefix = "--cppl-proof-cache-memory=";
                const std::string_view value = std::string_view(argument).substr(prefix.size());
                std::size_t bytes = 0;
                const auto parsed = std::from_chars(value.data(), value.data() + value.size(), bytes);
                if (parsed.ec != std::errc{} || parsed.ptr != value.data() + value.size() || bytes == 0 ||
                    bytes > (std::size_t{64} << 20U)) {
                    options.errors.emplace_back("'--cppl-proof-cache-memory' needs a byte count from 1 to 67108864");
                } else if (options.proof_cache_memory != 0) {
                    options.errors.emplace_back("'--cppl-proof-cache-memory' is given more than once");
                } else {
                    options.proof_cache_memory = bytes;
                }
            } else if (argument.starts_with("--cppl-proof-cache=")) {
                const std::string path = argument.substr(std::string_view("--cppl-proof-cache=").size());
                if (path.empty()) {
                    options.errors.emplace_back("'--cppl-proof-cache=' names no directory");
                } else if (!options.proof_cache.empty()) {
                    options.errors.emplace_back("'--cppl-proof-cache' is given more than once");
                } else {
                    options.proof_cache = path;
                }
            } else if (argument.starts_with("--cppl-profile=")) {
                // Only the `--cppl-` spelling is CPPL's. Clang's own
                // `--profile` is an ordinary argument and reaches Clang
                // unchanged (SPEC.md MEM-034, MEM-035).
                const std::string name = argument.substr(std::string_view("--cppl-profile=").size());
                if (const std::optional<Policy> policy = policy_named(name)) {
                    options.profile = strongest(options.profile, *policy);
                    options.profile_requests.push_back(*policy);
                } else {
                    options.errors.push_back("'--cppl-profile=" + name +
                                             "' names no memory safety profile: the profiles are 'memory-safe' and "
                                             "'memory-safe-strict'");
                }
            } else if (argument.starts_with("--cppl-proof-cache-stats=")) {
                const std::string path = argument.substr(std::string_view("--cppl-proof-cache-stats=").size());
                if (path.empty()) {
                    options.errors.emplace_back("'--cppl-proof-cache-stats=' names no file");
                } else if (!options.proof_cache_stats.empty()) {
                    options.errors.emplace_back("'--cppl-proof-cache-stats' is given more than once");
                } else {
                    options.proof_cache_stats = path;
                }
            } else {
                options.errors.push_back("unknown CPPL option '" + argument + "'");
            }
            continue;
        }

        // The arguments are handed on without the `--`, since each command made
        // of them may end in options. An input named `-E` is kept as the path
        // `./-E`, which no command reads as an option.
        if (inputs_only && argument.size() > 1 && argument.starts_with("-")) {
            argument.insert(0, "./");
        } else if (argument == "--" && values_left == 0) {
            inputs_only = true;
            continue;
        }

        // Each command made of the arguments then treats a dependency file the
        // same, however the build asks for it.
        if (const auto asked = values_left == 0 ? dependency_options(argument) : std::vector<std::string>{};
            !asked.empty()) {
            for (std::size_t at = 0; at < asked.size(); ++at) {
                options.arguments.push_back(asked[at]);
                options.option_value.push_back(at == 2); // the file `-MF` names
            }
            continue;
        }

        // C++L's own after a command that takes them, and Clang's wherever
        // else they stand: a build's `--coverage` still instruments for gcov.
        if (values_left == 0) {
            if (argument == "--json" && options.command != Command::Build) {
                options.json_diagnostics = true;
                continue;
            }
            if (argument == "--coverage" && options.command == Command::Check) {
                options.coverage = true;
                continue;
            }
        }

        options.arguments.push_back(argument);
        options.option_value.push_back(values_left != 0);

        if (values_left != 0) {
            --values_left;
            const std::size_t before = options.arguments.size() - 2;
            if (options.arguments[before] == "-o" && !options.option_value[before]) {
                options.output = argument;
            }
            if ((options.arguments[before] == "-x" || options.arguments[before] == "--language") &&
                !options.option_value[before]) {
                type = argument == "none" ? std::string{} : argument;
            }
            continue;
        }

        if (argument == "--help" || argument == "-h") {
            options.help = true;
            continue;
        }

        if (argument.starts_with("-")) {
            values_left = separate_values(argument);
            if (std::ranges::find(kPassthroughOptions, argument) != kPassthroughOptions.end()) {
                options.passthrough = true;
            }
            // A version is asked of the compiler, whichever command asks it.
            if (argument == "--version") {
                options.command = Command::Build;
            }
            if (argument == "-x" || argument == "--language") {
                options.explicit_language = true;
            }
            if (const std::optional<std::string> joined = joined_language(argument)) {
                options.explicit_language = true;
                type = *joined == "none" ? std::string{} : *joined;
            }
            objective_c = objective_c || argument == "-ObjC";
            objective_cpp = objective_cpp || argument == "-ObjC++";
            if (argument == "-c" || argument == "-S" || argument == "-fsyntax-only") {
                options.compile_only = true;
            }
            continue;
        }

        // Every input, whatever it is: a source, an object, a library.
        options.positional.push_back(options.arguments.size() - 1);
        typed.emplace_back(options.arguments.size() - 1, type);
    }
    for (const auto& [index, selected] : typed) {
        options.positional_type.push_back(selected);
        if (std::optional<Input> input =
                classify(options.arguments[index], index, selected, objective_c, objective_cpp)) {
            options.inputs.push_back(std::move(*input));
        }
    }

    // The trust report as a command is the one document it prints.
    const bool two_reports = options.trust_report && options.command != Command::TrustReport;
    if (options.json_diagnostics &&
        (options.command == Command::Build || two_reports || options.passthrough || options.inputs.empty())) {
        options.errors.emplace_back("'--json' needs check, prove, explain or trust-report with source input and "
                                    "exclusive use of stdout (omit --cppl-trust-report)");
    }
    if (options.coverage &&
        (options.command != Command::Check || options.trust_report || options.passthrough || options.inputs.empty())) {
        options.errors.emplace_back("'--coverage' needs check with source input and exclusive use of stdout "
                                    "(omit --cppl-trust-report)");
    }
    if (!options.obligation.empty() && options.command != Command::Explain) {
        options.errors.emplace_back("'--cppl-obligation' names the obligation 'cppl explain' explains, and this "
                                    "command is 'cppl " +
                                    std::string(describe(options.command)) + "'");
    }

    // The mode an interface is bound to and a trust report names, whichever
    // spelling Clang was given it in (SPEC.md TUBOUND-005).
    options.standard = selected_standard(options.arguments);

    // Evidence is what the kernel accepted for one translation unit, so it is
    // written for a command that compiles exactly one.
    if (!options.emit_evidence.empty() && (options.passthrough || options.inputs.size() != 1)) {
        options.errors.push_back("'--cppl-emit-evidence' records the proof evidence of one translation unit, and "
                                 "this command compiles " +
                                 (options.passthrough ? std::string("none") : std::to_string(options.inputs.size())));
    }
    if (options.proof_cache_limit != 0 && options.proof_cache.empty()) {
        options.errors.emplace_back("'--cppl-proof-cache-limit' needs a directory named by '--cppl-proof-cache'");
    }
    if (options.proof_cache_memory != 0 && !options.proof_cache.empty()) {
        options.errors.emplace_back("'--cppl-proof-cache-memory' and '--cppl-proof-cache' select different stores");
    }
    if (!options.proof_cache_stats.empty() && options.proof_cache.empty() && options.proof_cache_memory == 0) {
        options.errors.emplace_back("'--cppl-proof-cache-stats' reports how a proof cache was used, and no "
                                    "'--cppl-proof-cache' names one");
    }
    return options;
}

// The document as `cppl` reads a unit of its name given the same arguments,
// by the same options parse (RFC 0032 CLI-001, CLI-024): the language the `-x`
// before it selects, else `-ObjC` or `-ObjC++`, else its name. A name `cppl`
// reads as no source of its own, such as a `.c` or `.m` file's, is compiled in
// the language Clang selects by it, which CPPL does not verify; it is returned
// as such, with no `type`.
Input buffer_language(const std::string& path, const std::vector<std::string>& arguments) {
    std::vector<std::string> words{"cppl", describe(Command::Check)};
    words.insert(words.end(), arguments.begin(), arguments.end());
    words.push_back(path);
    std::vector<const char*> argv;
    argv.reserve(words.size());
    for (const std::string& word : words) {
        argv.push_back(word.c_str());
    }
    const Options options = parse(static_cast<int>(argv.size()), argv.data());
    for (auto input = options.inputs.rbegin(); input != options.inputs.rend(); ++input) {
        if (input->argument_index + 1 == options.arguments.size() && input->path == path) {
            return *input;
        }
    }
    Input other;
    other.path = path;
    other.language = Language::Unsupported;
    other.type.clear();
    return other;
}

} // namespace cppl::driver
