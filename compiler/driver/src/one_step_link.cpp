#include "one_step_link.hpp"

#include "arguments.hpp"
#include "cppl/artifact/interface.hpp"
#include "cppl/driver/crash.hpp"
#include "cppl/driver/options.hpp"
#include "cppl/driver/process.hpp"
#include "cppl/driver/trust_report.hpp"
#include "link_binding.hpp"
#include "native_files.hpp"
#include "shared_definitions.hpp"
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

// Whether the option asks for a file a compile names after its object or after
// what the command writes: coverage notes, split debug information, saved
// temporaries, a time trace, stack usage, an optimization record.
bool asks_for_side_file(std::string_view argument) {
    constexpr auto kOptions = std::to_array<std::string_view>(
        {"--coverage", "-coverage", "-ftest-coverage", "-fprofile-arcs", "-gsplit-dwarf", "-gsplit-dwarf=split",
         "-save-temps", "--save-temps", "-ftime-trace", "-fstack-usage", "-fsave-optimization-record"});
    constexpr auto kJoined = std::to_array<std::string_view>(
        {"-save-temps=", "--save-temps=", "-fsave-optimization-record=", "-foptimization-record-passes="});
    return std::ranges::contains(kOptions, argument) ||
           std::ranges::any_of(kJoined, [argument](std::string_view option) { return argument.starts_with(option); });
}

// Clang writes the statistics of such a compile beside its temporary object,
// among the files no one asked to keep.
bool saves_statistics_beside_object(std::string_view argument) {
    return argument == "-save-stats=obj" || argument == "--save-stats=obj";
}

bool records_optimization(std::string_view argument) {
    return argument.starts_with("-fsave-optimization-record") || argument.starts_with("-foptimization-record-passes=");
}

bool reports_stack_usage(std::string_view argument) {
    return argument == "-fstack-usage";
}

bool saves_temporaries(std::string_view argument) {
    return argument == "-save-temps" || argument == "--save-temps" || argument.starts_with("-save-temps=") ||
           argument.starts_with("--save-temps=");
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

// The last such option, the one Clang obeys.
std::optional<std::string> last_option_where(const Options& options, bool (*matches)(std::string_view)) {
    std::optional<std::string> last;
    for (std::size_t index = 0; index < options.arguments.size(); index += option_span(options, index)) {
        if (!std::ranges::contains(options.positional, index) && matches(options.arguments[index])) {
            last = options.arguments[index];
        }
    }
    return last;
}

std::string stem_of(const std::string& source) {
    return std::filesystem::path(source).stem().string();
}

// Where Clang keeps the object of `source` when the command saves its
// temporaries: in the current directory, or beside the output for `obj`.
// Nothing when the command saves none.
std::optional<std::filesystem::path> saved_object(const Options& options, const std::string& source) {
    const std::optional<std::string> option = last_option_where(options, saves_temporaries);
    if (!option.has_value()) {
        return std::nullopt;
    }
    const std::filesystem::path name = stem_of(source) + ".o";
    return option->ends_with("=obj") ? std::filesystem::path(options.output).parent_path() / name : name;
}

// The options that have a compile to an object of its own write its side files
// where the one command would: coverage notes, split debug information and a
// time trace after `-dumpdir`, an optimization record in the current directory
// after the source, and stack usage after the output. They stand before the
// command's own, so a name it gives itself is the one Clang obeys.
std::vector<std::string> side_file_options(const Options& options, const std::string& source) {
    std::vector<std::string> arguments = {"-dumpdir",
                                          (options.output.empty() ? std::string("a") : options.output) + "-"};
    if (option_where(options, records_optimization).has_value()) {
        constexpr std::string_view kFormat = "-fsave-optimization-record=";
        const std::optional<std::string> format = last_option_where(
            options, [](std::string_view argument) { return argument.starts_with("-fsave-optimization-record="); });
        arguments.push_back("-foptimization-record-file=" + stem_of(source) + ".opt." +
                            (format.has_value() ? format->substr(kFormat.size()) : std::string("yaml")));
    }
    if (option_where(options, reports_stack_usage).has_value()) {
        const std::filesystem::path file = options.output.empty()
                                               ? std::filesystem::path(stem_of(source) + ".su")
                                               : std::filesystem::path(options.output).replace_extension(".su");
        arguments.insert(arguments.end(), {"-Xclang", "-stack-usage-file", "-Xclang", file.string()});
    }
    return arguments;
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

// Why the objects a command saving its temporaries keeps cannot each be the
// one it compiled: whether Clang compiles an input is not known, two sources
// are saved as one object, or a source's object would replace another input or
// the output.
std::optional<std::string> saved_objects_problem(const Options& options) {
    const std::optional<std::string> option = last_option_where(options, saves_temporaries);
    if (!option.has_value()) {
        return std::nullopt;
    }
    const auto placed = [](const std::filesystem::path& path) {
        std::error_code error;
        const std::filesystem::path absolute =
            std::filesystem::weakly_canonical(std::filesystem::absolute(path, error), error);
        return error ? path.lexically_normal().string() : absolute.string();
    };
    std::map<std::string, std::string> taken;
    for (const std::size_t index : options.positional) {
        taken.emplace(placed(options.arguments[index]), options.arguments[index]);
    }
    if (!options.output.empty()) {
        taken.emplace(placed(options.output), options.output);
    }
    constexpr auto kSources = std::to_array<std::string_view>({".s", ".S", ".ll", ".bc"});
    for (std::size_t slot = 0; slot < options.positional.size(); ++slot) {
        if (!is_source(options, slot)) {
            continue;
        }
        const std::size_t index = options.positional[slot];
        const std::string& given = options.arguments[index];
        if (options.positional_type[slot].empty() &&
            !std::ranges::contains(options.inputs, index, &Input::argument_index) &&
            !std::ranges::contains(kSources, std::filesystem::path(given).extension().string())) {
            return "'" + *option + "' keeps the object of each source, and '" + given +
                   "' is neither a source nor a native file cppl knows; name its language with '-x'";
        }
        const std::filesystem::path object = saved_object(options, given).value_or(std::filesystem::path{});
        if (const auto [other, added] = taken.emplace(placed(object), given); !added) {
            return "'" + *option + "' keeps the object of '" + given + "' as '" + object.string() + "', and '" +
                   other->second +
                   "' is named or kept there too; compile each unit with '-c', and link the objects with cppl";
        }
    }
    return std::nullopt;
}

// The command that compiles the input at `source`, its place in
// Options::arguments, to `object`, as the command given would: with every
// option that affects it, from its runtime program when it is a verified unit.
std::vector<std::string> compiling(const Options& options, std::size_t source, const RuntimePrograms& replacements,
                                   const std::string& overlay, std::string_view target,
                                   const std::filesystem::path& object) {
    Options alone = naming(options, {{source, options.arguments[source]}});
    alone.compile_only = true;
    RuntimePrograms replaced;
    std::vector<std::string> dependencies;
    if (const auto runtime = replacements.find(source); runtime != replacements.end()) {
        replaced.emplace(alone.positional.front(), runtime->second);
    } else {
        // A dependency file names what the command writes, not the object.
        Input input;
        input.path = options.arguments[source];
        dependencies = dependency_output(options, input);
    }
    std::vector<std::string> arguments = side_file_options(options, options.arguments[source]);
    const std::vector<std::string> given = compile_arguments(alone, replaced, overlay, target);
    arguments.insert(arguments.end(), given.begin(), given.end());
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
    if (const std::optional<std::string> option = option_where(options, saves_statistics_beside_object)) {
        return "'" + *option +
               "' writes a file beside an object, and this command keeps the objects it compiles only until it "
               "has checked and linked them; compile each unit with '-c', and link the objects with cppl";
    }
    if (option_where(options, asks_for_side_file).has_value()) {
        // The side files are named after the output, so it must be known.
        if (auto problem = output_spelling_problem(options)) {
            return problem;
        }
    }
    return saved_objects_problem(options);
}

int run_one_step_link(const Options& options, const RuntimePrograms& replacements,
                      const std::vector<std::string>& programs, const std::string& overlay, std::string_view target,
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
        // Named apart, as Clang names its temporary objects, since a file an
        // option puts in a directory is named after the object.
        const std::filesystem::path object =
            saved_object(options, given).value_or(directory / (stem_of(given) + "-" + std::to_string(slot) + ".o"));
        const ProcessResult result =
            run(options.clang, compiling(options, index, replacements, overlay, target, object));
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
        // Assembly and IR inputs can produce objects too, without a
        // preprocessed C++ program. They occupy no slot in programs.
        artifact::Definitions definitions;
        const auto source = std::ranges::find(options.inputs, index, &Input::argument_index);
        if (source != options.inputs.end()) {
            const auto position = static_cast<std::size_t>(source - options.inputs.begin());
            auto unit = unit_definitions(options, position, programs, scratch, target);
            if (!unit) {
                std::cerr << "cppl: error: " << unit.error() << "\n";
                return 1;
            }
            definitions = std::move(*unit);
        }
        compiled.push_back(CompiledInput{
            link.positional[slot], options.arguments[index],
            records == relies.end() ? std::vector<artifact::Dependency>{} : records->second, std::move(definitions)});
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
