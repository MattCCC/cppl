#include "arguments.hpp"

#include "cppl/driver/options.hpp"

#include <algorithm>
#include <array>
#include <cstddef>
#include <filesystem>
#include <map>
#include <optional>
#include <string>
#include <string_view>
#include <system_error>
#include <utility>
#include <vector>

namespace cppl::driver::detail {

namespace {

// Whether the argument at `index` is the value of the option before it, as
// Clang's driver reads the command line (Options::option_value).
bool option_value(const Options& options, std::size_t index) {
    return index < options.option_value.size() && options.option_value[index];
}

} // namespace

// The first argument the Clang driver reads as a response file: one beginning
// with `@`, wherever it stands, the value of an option too. The driver's own
// program replaces it with the arguments the file holds before it reads any;
// libclang, which makes the analysis, never does (TRUST.md TCB-CLANG-006).
std::optional<std::string> response_file(const Options& options) {
    const auto named =
        std::ranges::find_if(options.arguments, [](const std::string& argument) { return argument.starts_with('@'); });
    if (named == options.arguments.end()) {
        return std::nullopt;
    }
    return *named;
}

// How many arguments the option at `index` spans with its values.
std::size_t option_span(const Options& options, std::size_t index) {
    std::size_t end = index + 1;
    while (end < options.arguments.size() && option_value(options, end)) {
        ++end;
    }
    return end - index;
}

namespace {

// Whether an option has Clang print each command it runs, beside running it.
bool prints_commands(std::string_view option) {
    return option == "-v" || option == "--verbose";
}

// Whether the option at `index` has Clang write the unit's module interface.
bool module_interface_option(const Options& options, std::size_t index) {
    return options.arguments[index] == "-Xclang" && option_span(options, index) == 2 &&
           options.arguments[index + 1] == "-emit-module-interface";
}

} // namespace

bool verbose(const Options& options) {
    for (std::size_t index = 0; index < options.arguments.size(); index += option_span(options, index)) {
        if (prints_commands(options.arguments[index])) {
            return true;
        }
    }
    return false;
}

bool emits_module_interface(const Options& options) {
    for (std::size_t index = 0; index < options.arguments.size(); index += option_span(options, index)) {
        if (module_interface_option(options, index)) {
            return true;
        }
    }
    return false;
}

// The user's command line with the parts that select output and inputs removed,
// so the same configuration can drive preprocessing and semantic analysis.
// Every input goes, whatever it is: another source, an object or a library is
// no part of how one unit reads, and preprocessing it beside the unit would ask
// for an output each. So does every option that selects the language of an
// input (`-x` in each spelling, `-ObjC`, `-ObjC++`): each command that reads a
// unit names the unit's own language before it, which an option left here
// could override for one unit and not another (RFC 0032 CLI-001, CLI-002).
// So does `-v`: a command that only asks Clang prints nothing of its own.
// Everything that affects C++ meaning is kept (ARCHITECTURE.md 80).
//
// An option goes with every value it has and none it does not, and a value is
// never taken for an option or an input: `-Xclang -c` keeps its `-c`, and
// `--include-directory dir` keeps its `dir`. Either cut otherwise would leave
// an option to take the next argument as its value here and not in the command
// the program is compiled with (SPEC.md ARITH-014).
std::vector<std::string> base_arguments(const Options& options) {
    std::vector<bool> is_input(options.arguments.size(), false);
    for (const std::size_t index : options.positional) {
        if (index < is_input.size()) {
            is_input[index] = true;
        }
    }

    std::vector<std::string> arguments;
    for (std::size_t index = 0; index < options.arguments.size();) {
        const std::string& argument = options.arguments[index];
        const std::size_t span = option_span(options, index);
        // Emitting a module interface is an output action, like -c. Keep
        // it on the erased compilation only, never on a target probe.
        const bool removed =
            module_interface_option(options, index) || argument == "-o" || argument == "-c" || argument == "-S" ||
            is_input[index] ||
            (!option_value(options, index) &&
             (argument == "-x" || argument == "--language" || argument == "-ObjC" || argument == "-ObjC++" ||
              joined_language(argument).has_value() || prints_commands(argument)));
        if (!removed) {
            for (std::size_t kept = index; kept < index + span; ++kept) {
                arguments.push_back(options.arguments[kept]);
            }
        }
        index += span;
    }
    return arguments;
}

// The options that have the preprocessing of `input` write the dependency file
// the build asked for with `-MD` or `-MMD` where Clang would write it for the
// build's own command, naming the target Clang would name. Preprocessing writes
// a scratch file, which Clang would otherwise name as the target and derive the
// dependency file's name from; and the runtime program compiled afterwards is
// already preprocessed, so its compile writes none. Nothing when none was asked
// for.
std::vector<std::string> dependency_output(const Options& options, const Input& input) {
    bool wanted = false;
    bool named_file = false;
    bool named_target = false;
    for (const std::string& argument : options.arguments) {
        wanted = wanted || argument == "-MD" || argument == "-MMD";
        named_file = named_file || argument.starts_with("-MF");
        named_target = named_target || argument.starts_with("-MT") || argument.starts_with("-MQ");
    }
    std::vector<std::string> added;
    if (!wanted) {
        return added;
    }
    const std::filesystem::path given(input.path);
    // As Clang names them: after the output when there is one, else after the
    // input, in the current directory.
    if (!named_file) {
        std::filesystem::path file = options.output.empty()
                                         ? std::filesystem::path(given.stem().string() + ".d")
                                         : std::filesystem::path(options.output).replace_extension(".d");
        added.emplace_back("-MF");
        added.push_back(file.string());
    }
    if (!named_target) {
        std::filesystem::path target =
            options.output.empty() ? given.filename().replace_extension(".o") : std::filesystem::path(options.output);
        added.emplace_back("-MQ");
        added.push_back(target.string());
    }
    return added;
}

namespace {

// Whether Clang compiles an input of this name without preprocessing it: an
// object, a library, or text already preprocessed. Any other input may be
// preprocessed, and needs the options only preprocessing reads.
bool unpreprocessed_input(std::string_view path) {
    constexpr auto kExtensions = std::to_array<std::string_view>(
        {".o", ".obj", ".a", ".lib", ".so", ".dylib", ".tbd", ".dll", ".ii", ".i", ".mii", ".mi", ".bc", ".ll", ".s"});
    return path.find(".so.") != std::string_view::npos ||
           std::ranges::any_of(kExtensions, [path](std::string_view extension) {
               return path.size() > extension.size() && path.ends_with(extension);
           });
}

// Whether Clang reads an input `-x` names this language for as text already
// preprocessed, or as no source at all. Any language not known to be either
// counts as preprocessed, so an option it may read is never left out.
bool unpreprocessed_type(std::string_view type) {
    constexpr auto kTypes =
        std::to_array<std::string_view>({"cpp-output", "c-cpp-output", "c++-cpp-output", "objective-c-cpp-output",
                                         "objective-c++-cpp-output", "assembler", "ir", "lto-ir", "ast"});
    return std::ranges::find(kTypes, type) != kTypes.end();
}

// Whether the driver reads `-isysroot` wherever it compiles for `target`, and
// not only where it preprocesses. It does for Apple's systems: the SDK gives the
// version a program says it was built with and, where nothing else names them,
// the system it runs on, the version of that and whether it is a simulator. A
// target that is not known counts as one of them, since an option reported
// unused is better than one lost unseen.
bool reads_sdk(std::string_view target) {
    constexpr auto kSystems = std::to_array<std::string_view>(
        {"darwin", "macos", "ios", "tvos", "watchos", "xros", "visionos", "driverkit", "bridgeos"});
    if (target.empty()) {
        return true;
    }
    // The system stands after the architecture and the vendor. A triple such as
    // `wasm32` names none.
    const std::size_t vendor = target.find('-');
    const std::size_t system = vendor == std::string_view::npos ? vendor : target.find('-', vendor + 1);
    return system != std::string_view::npos &&
           std::ranges::any_of(kSystems, [name = target.substr(system + 1)](std::string_view known) {
               return name.starts_with(known);
           });
}

// How many arguments, from `index`, an option spans that only preprocessing
// reads, and that a compile of preprocessed text alone reports unused; 0 for
// any other. The search paths and the standard library a link also reads are
// among them only when nothing is linked, and `-isysroot` then only where the
// compile for `target` does not read it.
std::size_t preprocessing_only(const std::vector<std::string>& arguments, std::size_t index, bool compile_only,
                               std::string_view target) {
    constexpr auto kSeparate = std::to_array<std::string_view>({"-I",
                                                                "-isystem",
                                                                "-iquote",
                                                                "-idirafter",
                                                                "-include",
                                                                "-imacros",
                                                                "-U",
                                                                "-MF",
                                                                "-MT",
                                                                "-MQ",
                                                                "-iprefix",
                                                                "-iwithprefix",
                                                                "-iwithprefixbefore",
                                                                "-isystem-after",
                                                                "-cxx-isystem",
                                                                "-iframework",
                                                                "-iwithsysroot",
                                                                "-iframeworkwithsysroot",
                                                                "-include-pch",
                                                                "-Xpreprocessor"});
    constexpr auto kJoined =
        std::to_array<std::string_view>({"-I", "-U", "-isystem", "-iquote", "-idirafter", "-imacros", "-MF", "-MT",
                                         "-MQ", "-iframework", "--embed-dir=", "-Wp,"});
    constexpr auto kSwitches = std::to_array<std::string_view>({"-MD", "-MMD", "-MP", "-MG", "-MV", "-nostdinc++"});
    constexpr auto kSearchSeparate = std::to_array<std::string_view>({"-isysroot", "-F"});
    constexpr auto kSearchJoined = std::to_array<std::string_view>({"-isysroot", "-F", "-stdlib="});
    const std::string_view argument = arguments[index];
    const auto separate = [&](const auto& options) {
        return std::ranges::find(options, argument) != options.end();
    };
    const auto joined = [&](const auto& options) {
        return std::ranges::any_of(options, [argument](std::string_view option) {
            return argument.size() > option.size() && argument.starts_with(option);
        });
    };
    if (argument.starts_with("-isysroot") && reads_sdk(target)) {
        return 0;
    }
    const std::size_t value = index + 1 < arguments.size() ? 2 : 1;
    if (separate(kSeparate) || (compile_only && separate(kSearchSeparate))) {
        return value;
    }
    if (separate(kSwitches) || joined(kJoined) || (compile_only && joined(kSearchJoined))) {
        return 1;
    }
    return 0;
}

} // namespace

std::vector<std::string> runtime_arguments(const std::vector<std::string>& arguments, std::string_view target) {
    std::vector<std::string> kept;
    for (std::size_t index = 0; index < arguments.size();) {
        const std::size_t end = std::min(arguments.size(), index + 1 + separate_values(arguments[index]));
        if (preprocessing_only(arguments, index, true, target) == 0) {
            kept.insert(kept.end(), arguments.begin() + static_cast<std::ptrdiff_t>(index),
                        arguments.begin() + static_cast<std::ptrdiff_t>(end));
        }
        index = end;
    }
    return kept;
}

// The command the C++ compiler runs: the build's own, with each verified unit
// replaced by its runtime program. The program is preprocessed text, so its
// unit's language is selected for it, whatever its scratch file is named (RFC
// 0032 CLI-008), and the selection in effect before it is restored for
// whatever input follows, an object or a library as much as a source. When no
// input is left that is preprocessed, the options only preprocessing reads
// were read when each unit was, and are left out rather than reported unused;
// so are `-ObjC` and `-ObjC++` when no input is left whose language they
// select, each having had its own selected already.
//
// Where a loop of a unit may not end, Clang is kept from the assumption that it
// does (SPEC.md CORRECT-007). One list of options holds for every input, so the
// others of the command are compiled without the assumption as well.
std::vector<std::string> compile_arguments(const Options& options, const RuntimePrograms& replacements,
                                           const std::string& overlay, std::string_view target) {
    // What Clang still reads as a source by its name, and what it still reads
    // as a source in the language `-x` selects for it.
    bool named_sources = false;
    bool preprocessing = false;
    for (std::size_t slot = 0; slot < options.positional.size(); ++slot) {
        const std::size_t index = options.positional[slot];
        if (replacements.contains(index)) {
            continue;
        }
        const std::string_view type =
            slot < options.positional_type.size() ? std::string_view(options.positional_type[slot]) : "";
        if (type.empty()) {
            named_sources = named_sources || !unpreprocessed_input(options.arguments[index]);
            preprocessing = preprocessing || !unpreprocessed_input(options.arguments[index]);
        } else {
            preprocessing = preprocessing || !unpreprocessed_type(type);
        }
    }
    std::vector<std::string> arguments;
    arguments.reserve(options.arguments.size() + 2);
    // It stands before those of the command, the last of which may lack the
    // value it takes.
    if (std::ranges::any_of(replacements, [](const auto& unit) { return unit.second.loops_may_not_end; })) {
        arguments.emplace_back("-fno-finite-loops");
    }
    if (!overlay.empty()) {
        arguments.emplace_back("-vfsoverlay");
        arguments.push_back(overlay);
    }
    for (std::size_t index = 0; index < options.arguments.size(); ++index) {
        if (!replacements.empty() && !named_sources && !option_value(options, index) &&
            (options.arguments[index] == "-ObjC" || options.arguments[index] == "-ObjC++")) {
            continue;
        }
        if (!replacements.empty() && !preprocessing) {
            // An option's value stays with its option, whatever it says, and an
            // option left out takes its values with it (SPEC.md ARITH-014).
            if (!option_value(options, index) &&
                preprocessing_only(options.arguments, index, options.compile_only, target) != 0) {
                index += option_span(options, index) - 1;
                continue;
            }
        }
        const auto replacement = replacements.find(index);
        if (replacement == replacements.end()) {
            arguments.push_back(options.arguments[index]);
            continue;
        }
        const bool more_inputs_follow =
            std::ranges::any_of(options.positional, [index](std::size_t later) { return later > index; });
        const auto input = std::ranges::find(options.inputs, index, &Input::argument_index);
        const Language language = input != options.inputs.end() ? input->language : Language::Cpp;
        arguments.emplace_back("-x");
        arguments.emplace_back(preprocessed_type(language));
        // An Objective-C++ unit is named as it was given, and the overlay
        // reads its runtime program in its place (`runtime_overlay`).
        arguments.push_back(language == Language::ObjectiveCpp && !overlay.empty() ? options.arguments[index]
                                                                                   : replacement->second.path);
        if (more_inputs_follow) {
            arguments.emplace_back("-x");
            arguments.push_back(input != options.inputs.end() && !input->explicit_type.empty() ? input->explicit_type
                                                                                               : "none");
        }
    }
    return arguments;
}

namespace {

// `text` as a JSON string, quoted.
std::string json_string(std::string_view text) {
    std::string quoted = "\"";
    for (const char character : text) {
        const auto byte = static_cast<unsigned char>(character);
        if (character == '"' || character == '\\') {
            quoted.push_back('\\');
            quoted.push_back(character);
        } else if (byte < 0x20U) {
            constexpr std::string_view kHex = "0123456789abcdef";
            quoted += "\\u00";
            quoted.push_back(kHex[byte >> 4U]);
            quoted.push_back(kHex[byte & 0xfU]);
        } else {
            quoted.push_back(character);
        }
    }
    quoted.push_back('"');
    return quoted;
}

} // namespace

std::optional<std::string> runtime_overlay(const Options& options, const RuntimePrograms& replacements) {
    std::map<std::string, std::string> files;
    for (const auto& [index, runtime] : replacements) {
        const auto input = std::ranges::find(options.inputs, index, &Input::argument_index);
        if (input == options.inputs.end() || input->language != Language::ObjectiveCpp) {
            continue;
        }
        files.emplace(input->path, runtime.path);
    }
    return file_overlay(files);
}

std::optional<std::string> file_overlay(const std::map<std::string, std::string>& files) {
    std::string roots;
    for (const auto& [name, runtime] : files) {
        std::error_code error;
        const std::filesystem::path original = std::filesystem::absolute(name, error).lexically_normal();
        if (error) {
            return std::nullopt;
        }
        roots += std::string(roots.empty() ? "" : ", ") +
                 "{\"type\": \"file\", \"name\": " + json_string(original.string()) +
                 ", \"external-contents\": " + json_string(std::filesystem::absolute(runtime, error).string()) + "}";
        if (error) {
            return std::nullopt;
        }
    }
    if (roots.empty()) {
        return std::string{};
    }
    // The name a file is opened by, not the runtime program's, is what Clang
    // reports of it, so what it records of the unit's source is the source's.
    return "{\"version\": 0, \"use-external-names\": false, \"roots\": [" + roots + "]}\n";
}

namespace {

// Whether the option `argument` names a file the compile writes, or asks for
// one Clang names itself. `-fsyntax-only` already keeps Clang from writing an
// object, an assembly listing or a program; these write even then: a dependency
// file, a compilation-database fragment, serialized diagnostics, saved
// temporaries, a time trace.
bool names_an_output(std::string_view argument) {
    constexpr auto kExact =
        std::to_array<std::string_view>({"-o", "--output", "-c", "-S", "-MD", "-MMD", "-MF", "-MT", "-MQ", "-MP", "-MV",
                                         "-MJ", "-save-temps", "--save-temps", "-serialize-diagnostics",
                                         "--serialize-diagnostics", "-ftime-trace", "-gen-cdb-fragment-path"});
    constexpr auto kJoined = std::to_array<std::string_view>(
        {"--output=", "-MF", "-MT", "-MQ", "-MJ", "-save-temps=", "--save-temps=", "-ftime-trace=", "-ftime-trace-"});
    return std::ranges::find(kExact, argument) != kExact.end() ||
           std::ranges::any_of(kJoined, [argument](std::string_view option) {
               return argument.size() > option.size() && argument.starts_with(option);
           });
}

} // namespace

std::optional<std::string> restrict_to_verification(Options& options) {
    if (options.command == Command::Build) {
        return std::nullopt;
    }
    const std::string named = "'cppl " + std::string(describe(options.command)) + "'";
    if (options.passthrough || options.inputs.empty()) {
        return named + " verifies translation units, and this command compiles none";
    }
    for (const auto& [option, path] :
         {std::pair<std::string_view, const std::string*>{"--cppl-emit-interface", &options.emit_interface},
          std::pair<std::string_view, const std::string*>{"--cppl-emit-trust-report", &options.emit_trust_report},
          std::pair<std::string_view, const std::string*>{"--cppl-emit-projection", &options.emit_projection},
          std::pair<std::string_view, const std::string*>{"--cppl-emit-evidence", &options.emit_evidence}}) {
        if (!path->empty()) {
            return named + " writes nothing, and '" + std::string(option) + "' names a file to write";
        }
    }

    // The arguments kept, each option with all of its values or none of them,
    // and where each kept argument now stands.
    std::vector<std::string> arguments = {"-fsyntax-only", "-Qunused-arguments"};
    std::vector<bool> values(arguments.size(), false);
    std::map<std::size_t, std::size_t> moved;
    for (std::size_t index = 0; index < options.arguments.size();) {
        const std::size_t width = option_span(options, index);
        if (!names_an_output(options.arguments[index]) || option_value(options, index)) {
            for (std::size_t kept = index; kept < index + width; ++kept) {
                moved.emplace(kept, arguments.size());
                arguments.push_back(options.arguments[kept]);
                values.push_back(option_value(options, kept));
            }
        }
        index += width;
    }
    std::vector<std::size_t> positional;
    for (const std::size_t index : options.positional) {
        if (const auto found = moved.find(index); found != moved.end()) {
            positional.push_back(found->second);
        }
    }
    std::vector<Input> inputs;
    for (Input input : options.inputs) {
        if (const auto found = moved.find(input.argument_index); found != moved.end()) {
            input.argument_index = found->second;
            inputs.push_back(std::move(input));
        }
    }
    options.arguments = std::move(arguments);
    options.option_value = std::move(values);
    options.positional = std::move(positional);
    options.inputs = std::move(inputs);
    options.output.clear();
    options.compile_only = true;
    return std::nullopt;
}

} // namespace cppl::driver::detail
