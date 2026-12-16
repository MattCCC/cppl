#include "one_step_link.hpp"

#include "arguments.hpp"
#include "cppl/artifact/interface.hpp"
#include "cppl/driver/crash.hpp"
#include "cppl/driver/options.hpp"
#include "cppl/driver/process.hpp"
#include "cppl/driver/trust_report.hpp"
#include "link_binding.hpp"
#include "native_files.hpp"
#include "trust_report_text.hpp"

#include <algorithm>
#include <array>
#include <cstddef>
#include <filesystem>
#include <iostream>
#include <map>
#include <optional>
#include <string>
#include <string_view>
#include <system_error>
#include <utility>
#include <vector>

namespace cppl::driver::detail {
namespace {

// Whether `argument`, standing where an option may, has Clang's driver stop
// before it links, besides `-c`, `-S` and `-fsyntax-only`, which the command
// line's reader already knows (Options::compile_only).
bool stops_before_link(std::string_view argument) {
    constexpr auto kOptions = std::to_array<std::string_view>(
        {"--compile", "--assemble", "--preprocess", "--precompile", "--precompile-reduced-bmi", "-extract-api",
         "-module-file-info", "-verify-pch", "-rewrite-objc", "-rewrite-legacy-objc", "--migrate", "--analyze",
         "-emit-ast", "-emit-cir", "-emit-interface-stubs", "-print-supported-cpus", "--print-supported-cpus",
         "-print-enabled-extensions", "--print-enabled-extensions"});
    return std::ranges::contains(kOptions, argument);
}

// Whether the option has a compile write a file beside its object, named after
// it, or a program write one there when it runs.
bool writes_beside_object(std::string_view argument) {
    constexpr auto kOptions = std::to_array<std::string_view>(
        {"--coverage", "-coverage", "-ftest-coverage", "-fprofile-arcs", "-gsplit-dwarf", "-gsplit-dwarf=split",
         "-save-temps", "--save-temps", "-ftime-trace", "-fstack-usage", "-fsave-optimization-record"});
    constexpr auto kJoined =
        std::to_array<std::string_view>({"-save-temps=", "--save-temps=", "-fsave-optimization-record="});
    return std::ranges::contains(kOptions, argument) ||
           std::ranges::any_of(kJoined, [argument](std::string_view option) { return argument.starts_with(option); });
}

// The first argument of the command that is an option `matches` holds of,
// never the value of another option.
std::optional<std::string> option_where(const Options& options, bool (*matches)(std::string_view)) {
    for (std::size_t index = 0; index < options.arguments.size(); index += option_span(options, index)) {
        if (!std::ranges::contains(options.positional, index) && matches(options.arguments[index])) {
            return options.arguments[index];
        }
    }
    return std::nullopt;
}

void append(Options& command, std::string argument, bool value = false) {
    command.arguments.push_back(std::move(argument));
    command.option_value.push_back(value);
}

// The command given, naming of its inputs only those in `inputs`, each by its
// place in Options::arguments and where it stood among the options, as the
// order of objects and libraries is the link's. An input named as it was keeps
// the language `-x` selected for it; one named anew is an object, and no `-x`
// is left to say otherwise. Every other option stays, with all its values; the
// command is one part of the one given, so what only the other part reads is
// not reported unused.
Options naming(const Options& options, const std::map<std::size_t, std::string>& inputs) {
    Options command = options;
    command.arguments.clear();
    command.option_value.clear();
    command.inputs.clear();
    command.positional.clear();
    command.positional_type.clear();
    append(command, "-Qunused-arguments");
    for (std::size_t index = 0; index < options.arguments.size(); index += option_span(options, index)) {
        const std::string& argument = options.arguments[index];
        const auto slot = std::ranges::find(options.positional, index);
        if (slot == options.positional.end()) {
            if (argument == "-x" || argument == "--language" || joined_language(argument).has_value()) {
                continue;
            }
            for (std::size_t kept = index; kept < index + option_span(options, index); ++kept) {
                append(command, options.arguments[kept], kept != index);
            }
            continue;
        }
        const auto named = inputs.find(index);
        if (named == inputs.end()) {
            continue;
        }
        const bool as_given = named->second == argument;
        std::string type = as_given
                               ? options.positional_type[static_cast<std::size_t>(slot - options.positional.begin())]
                               : std::string{};
        if (!type.empty()) {
            append(command, "-x");
            append(command, type, true);
        }
        const auto input = std::ranges::find(options.inputs, index, &Input::argument_index);
        if (as_given && input != options.inputs.end()) {
            command.inputs.push_back(*input);
            command.inputs.back().argument_index = command.arguments.size();
        }
        command.positional.push_back(command.arguments.size());
        command.positional_type.push_back(std::move(type));
        append(command, named->second);
    }
    return command;
}

// Whether Clang compiles the input in `slot` of Options::positional: one C++L
// read, one whose language is selected for it, or one that is no native file.
bool is_source(const Options& options, std::size_t slot) {
    const std::size_t index = options.positional[slot];
    return !options.positional_type[slot].empty() ||
           std::ranges::contains(options.inputs, index, &Input::argument_index) ||
           !native_kind(options.arguments[index]).has_value();
}

// The command that compiles the input at `source`, its place in
// Options::arguments, to `object`, as the command given would: with every
// option that affects it, from its runtime program when it is a verified unit.
std::vector<std::string> compiling(const Options& options, std::size_t source,
                                   const std::map<std::size_t, std::string>& replacements, const std::string& overlay,
                                   const std::filesystem::path& object) {
    Options alone = naming(options, {{source, options.arguments[source]}});
    alone.compile_only = true;
    std::map<std::size_t, std::string> replaced;
    std::vector<std::string> dependencies;
    if (const auto runtime = replacements.find(source); runtime != replacements.end()) {
        replaced.emplace(alone.positional.front(), runtime->second);
    } else {
        // A dependency file names what the command writes, not the object.
        Input input;
        input.path = options.arguments[source];
        dependencies = dependency_output(options, input);
    }
    std::vector<std::string> arguments = compile_arguments(alone, replaced, overlay);
    arguments.insert(arguments.end(), dependencies.begin(), dependencies.end());
    // The last `-o` is the one Clang obeys.
    arguments.insert(arguments.end(), {"-c", "-o", object.string()});
    return arguments;
}

} // namespace

bool links_in_one_step(const Options& options) {
    return !options.passthrough && !options.compile_only && !options.inputs.empty() &&
           !options.import_interfaces.empty() && !option_where(options, stops_before_link).has_value();
}

std::optional<std::string> one_step_problem(const Options& options) {
    if (const std::optional<std::string> file = response_file(options)) {
        return "this command links what it compiles and reads arguments from the response file '" + *file +
               "', and the records it imports are bound only to inputs it names on its command line";
    }
    if (const std::optional<std::string> option = option_where(options, writes_beside_object)) {
        return "'" + *option +
               "' writes a file named after an object, and this command keeps the objects it compiles only until it "
               "has checked and linked them; compile each unit with '-c', and link the objects with cppl";
    }
    return std::nullopt;
}

int run_one_step_link(const Options& options, const std::map<std::size_t, std::string>& replacements,
                      const std::string& overlay,
                      const std::map<std::size_t, std::vector<artifact::Dependency>>& relies,
                      const std::filesystem::path& scratch, TrustSummary& summary) {
    // What the link names in place of each input: the object a source was
    // compiled to, and every other input as it was given.
    std::map<std::size_t, std::string> linked;
    int failure = 0;
    for (std::size_t slot = 0; slot < options.positional.size(); ++slot) {
        const std::size_t index = options.positional[slot];
        const std::string& given = options.arguments[index];
        linked.emplace(index, given);
        if (!is_source(options, slot)) {
            continue;
        }
        const Stage stage{"compiling a unit to link", given.c_str()};
        const std::filesystem::path directory = scratch / ("object-" + std::to_string(slot));
        std::error_code error;
        std::filesystem::create_directory(directory, error);
        if (error) {
            std::cerr << "cppl: error: could not create a directory for the object of '" << given << "'\n";
            return 1;
        }
        const std::filesystem::path object = directory / (std::filesystem::path(given).stem().string() + ".o");
        const ProcessResult result = run(options.clang, compiling(options, index, replacements, overlay, object));
        if (!result.started || result.signaled) {
            std::cerr << "cppl: error: " << result.error << "\n";
            return 1;
        }
        // As Clang does, every source is compiled, and the first that failed
        // gives the status.
        if (result.exit_code != 0) {
            failure = failure == 0 ? result.exit_code : failure;
            continue;
        }
        // Clang writes nothing for an input it takes for the linker's, which
        // validation then reads, or refuses, as the file it is.
        if (std::filesystem::exists(object, error)) {
            linked[index] = object.string();
        }
    }
    if (failure != 0) {
        return failure;
    }

    // Every input is linked, so each stands in the link's command in the slot
    // it was given in.
    const Options link = naming(options, linked);
    std::vector<CompiledInput> compiled;
    for (std::size_t slot = 0; slot < options.positional.size(); ++slot) {
        const std::size_t index = options.positional[slot];
        if (linked.at(index) == options.arguments[index]) {
            continue;
        }
        const auto records = relies.find(index);
        compiled.push_back(
            CompiledInput{link.positional[slot], options.arguments[index],
                          records == relies.end() ? std::vector<artifact::Dependency>{} : records->second});
    }

    const Stage stage{"validating and linking what was compiled"};
    SymbolReader symbols(scratch);
    const std::optional<LinkBinding> binding = validate_or_report(link, symbols, compiled);
    if (!binding.has_value()) {
        return 1;
    }
    const auto loaded = std::ranges::count_if(binding->records, &BoundRecord::shared);
    summary.link = LinkValidation{binding->records.size(), binding->relied, static_cast<std::size_t>(loaded)};
    if (options.trust_report) {
        print_trust_report(options, summary);
        std::cout << "\n";
        print_link_binding(*binding, std::cout);
    }

    const ProcessResult result = run(options.clang, link.arguments);
    if (!result.started || result.signaled) {
        std::cerr << "cppl: error: " << result.error << "\n";
        return 1;
    }
    return result.exit_code;
}

} // namespace cppl::driver::detail
