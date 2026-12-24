#include "cppl/lsp/compile_commands.hpp"

#include "cppl/driver/options.hpp"
#include "cppl/json/json.hpp"

#include <algorithm>
#include <array>
#include <cstddef>
#include <cstdint>
#include <filesystem>
#include <fstream>
#include <ios>
#include <optional>
#include <set>
#include <sstream>
#include <string>
#include <string_view>
#include <system_error>
#include <utility>
#include <vector>

namespace cppl::lsp {

namespace {

// Larger than any build's database; a file past it is not read at all.
constexpr std::uintmax_t kMaxDatabase = std::uintmax_t{512} * 1024 * 1024;

// Flags followed by a path, as a separate argument or joined to the flag.
constexpr auto kPathFlags = std::to_array<std::string_view>(
    {"-isystem", "-iquote", "-idirafter", "-iframework", "-isysroot", "-include", "-imacros", "-I", "-F"});

// Flags followed by a value that is not a path.
constexpr auto kValueFlags = std::to_array<std::string_view>({"-D", "-U"});

// Flags whose value is joined by `=`, kept whole. Every machine option
// (`-march=`, `-mabi=`, ...) is kept as well, by `machine_option`.
constexpr auto kJoinedFlags = std::to_array<std::string_view>(
    {"-std=", "--std=", "-stdlib=", "--target=", "--sysroot=", "--driver-mode=", "-fms-compatibility-version=",
     "-fpack-struct=", "-fclang-abi-compat=", "-fmacro-prefix-map=", "-ffile-prefix-map=", "-fconstexpr-depth=",
     "-fconstexpr-steps=", "-ftemplate-depth=", "-fbracket-depth=", "-fobjc-runtime="});

// `-f` options the editor leaves out because they cannot change what the text
// means: code generation, instrumentation, diagnostics and output. Any other
// `-f` option a build gives and the editor does not pass on makes the document
// unverifiable in the editor (`unpassed_option`), since it may change how the
// program reads.
constexpr auto kIgnorableFlagPrefixes = std::to_array<std::string_view>({"-fPIC",
                                                                         "-fpic",
                                                                         "-fPIE",
                                                                         "-fpie",
                                                                         "-fno-pic",
                                                                         "-fno-PIC",
                                                                         "-fno-pie",
                                                                         "-fno-PIE",
                                                                         "-fdiagnostics-",
                                                                         "-fno-diagnostics-",
                                                                         "-fcolor-diagnostics",
                                                                         "-fno-color-diagnostics",
                                                                         "-fansi-escape-codes",
                                                                         "-fmessage-length=",
                                                                         "-fcaret-diagnostics",
                                                                         "-fno-caret-diagnostics",
                                                                         "-fshow-column",
                                                                         "-fno-show-column",
                                                                         "-fomit-frame-pointer",
                                                                         "-fno-omit-frame-pointer",
                                                                         "-foptimize-sibling-calls",
                                                                         "-fno-optimize-sibling-calls",
                                                                         "-fstack-protector",
                                                                         "-fno-stack-protector",
                                                                         "-fstack-clash-protection",
                                                                         "-fno-stack-clash-protection",
                                                                         "-fcf-protection",
                                                                         "-fvisibility",
                                                                         "-ffunction-sections",
                                                                         "-fno-function-sections",
                                                                         "-fdata-sections",
                                                                         "-fno-data-sections",
                                                                         "-fcommon",
                                                                         "-fno-common",
                                                                         "-fsanitize",
                                                                         "-fno-sanitize",
                                                                         "-fprofile-",
                                                                         "-fno-profile-",
                                                                         "-fcoverage-",
                                                                         "-fdebug-",
                                                                         "-fno-debug-",
                                                                         "-flto",
                                                                         "-fno-lto",
                                                                         "-fplt",
                                                                         "-fno-plt",
                                                                         "-fasynchronous-unwind-tables",
                                                                         "-fno-asynchronous-unwind-tables",
                                                                         "-funwind-tables",
                                                                         "-fno-unwind-tables",
                                                                         "-fstrict-aliasing",
                                                                         "-fno-strict-aliasing",
                                                                         "-fsemantic-interposition",
                                                                         "-fno-semantic-interposition",
                                                                         "-fsyntax-only",
                                                                         "-ftime-trace"});

// Switches kept as they are: each defines a macro, changes the language, or
// changes the data model or the ABI a type has on the target.
constexpr auto kSwitches = std::to_array<std::string_view>({"-pthread",
                                                            "-nostdinc",
                                                            "-nostdinc++",
                                                            "-nostdlibinc",
                                                            "-ffreestanding",
                                                            "-fno-builtin",
                                                            "-fexceptions",
                                                            "-fno-exceptions",
                                                            "-fcxx-exceptions",
                                                            "-fno-cxx-exceptions",
                                                            "-frtti",
                                                            "-fno-rtti",
                                                            "-fchar8_t",
                                                            "-fno-char8_t",
                                                            "-fsigned-char",
                                                            "-funsigned-char",
                                                            "-fno-signed-char",
                                                            "-fno-unsigned-char",
                                                            "-fshort-wchar",
                                                            "-fno-short-wchar",
                                                            "-fshort-enums",
                                                            "-fno-short-enums",
                                                            "-fpack-struct",
                                                            "-fno-pack-struct",
                                                            "-fpcc-struct-return",
                                                            "-freg-struct-return",
                                                            "-fforce-enable-int128",
                                                            "-fno-force-enable-int128",
                                                            "-fwrapv",
                                                            "-fno-wrapv",
                                                            "-EB",
                                                            "-EL",
                                                            "--no-default-config",
                                                            "-fms-extensions",
                                                            "-fms-compatibility",
                                                            "-fno-ms-compatibility",
                                                            "-fopenmp",
                                                            "-fno-operator-names",
                                                            "-fsized-deallocation",
                                                            "-fno-sized-deallocation",
                                                            "-faligned-allocation",
                                                            "-fno-aligned-allocation",
                                                            "-fobjc-arc",
                                                            "-fno-objc-arc",
                                                            "-fobjc-weak",
                                                            "-fno-objc-weak",
                                                            "-fobjc-exceptions",
                                                            "-fno-objc-exceptions",
                                                            "-fobjc-arc-exceptions",
                                                            "-fno-objc-arc-exceptions",
                                                            "-fblocks",
                                                            "-fno-blocks"});

// Flags whose value is a separate argument that is dropped with them. Of those
// that pass an option on to a stage, the ones that cannot change how the text
// reads or what it is compiled for are here; the others make the document
// unverifiable in the editor (`unpassed_option`). `-mllvm` and `-mmlir` reach
// only code generation. What `-Xpreprocessor` hands on is read apart.
constexpr auto kDroppedWithValue =
    std::to_array<std::string_view>({"-o", "-MF", "-MT", "-MQ", "-MJ", "-x", "-Xclang", "-Xlinker", "-Xassembler",
                                     "-Xpreprocessor", "-mllvm", "-mmlir"});

// Flags followed by a separate value, kept with it: what the build compiles
// for, and the standard it compiles in.
constexpr auto kKeptWithValue = std::to_array<std::string_view>({"-target", "-arch", "-mthread-model", "--std"});

// How the options begin that a command may hand to the preprocessor, with `-Wp,`
// or `-Xpreprocessor`, for a document the editor verifies: those it hands on
// again, and those that change what the preprocessor prints or the dependency
// file and not how the text reads.
constexpr auto kHandedOn = std::to_array<std::string_view>(
    {"-D", "-U", "-I", "-F", "-include", "-imacros", "-isystem", "-iquote", "-idirafter"});
constexpr auto kPrintingFlags = std::to_array<std::string_view>(
    {"-H", "-C", "-P", "-dD", "-dI", "-v", "-MG", "-MP", "-MV", "-MT", "-MQ", "-sys-header-deps"});

// Whether `argument` is a machine option: the class of options (`-m32`, `-mx32`,
// `-mabi=`, `-mbig-endian`, `-mlong-double-64`, `-march=`, ...) that select the
// target's data model, ABI and instruction set. Every one is kept, so none a
// build compiles with is left out of how the editor reads the text.
bool machine_option(std::string_view argument) {
    return argument.size() > 2 && argument.starts_with("-m") && argument != "-mllvm" && argument != "-mmlir";
}

bool one_of(std::string_view word, const auto& words) {
    return std::ranges::find(words, word) != words.end();
}

bool begins_with_one_of(std::string_view word, const auto& flags) {
    return std::ranges::any_of(flags, [word](std::string_view flag) { return word.starts_with(flag); });
}

// Whether an option standing alone, its value joined to it, is passed on to
// how the editor reads the text.
bool passed_on(std::string_view argument) {
    return begins_with_one_of(argument, kValueFlags) || begins_with_one_of(argument, kJoinedFlags) ||
           one_of(argument, kSwitches) || machine_option(argument) ||
           (argument.starts_with("-O") && argument.size() <= 3);
}

bool ignorable_flag(std::string_view argument) {
    return begins_with_one_of(argument, kIgnorableFlagPrefixes);
}

std::string absolute(std::string_view path, const std::filesystem::path& directory) {
    const std::filesystem::path given(path);
    return (given.is_absolute() ? given : directory / given).lexically_normal().string();
}

std::filesystem::path normal(const std::filesystem::path& path) {
    std::error_code error;
    const std::filesystem::path whole = std::filesystem::absolute(path, error);
    return (error ? path : whole).lexically_normal();
}

std::vector<std::string> read_arguments(const json::Value& entry) {
    if (const json::Value* listed = entry.find("arguments"); listed != nullptr && listed->is_array()) {
        std::vector<std::string> arguments;
        for (const json::Value& argument : listed->as_array()) {
            if (argument.is_string()) {
                arguments.push_back(argument.as_string());
            }
        }
        return arguments;
    }
    if (const std::optional<std::string> command = entry.find_string("command")) {
        return split_command(*command);
    }
    return {};
}

// How alike two files are for sharing flags: the same name with another
// extension first, then the number of directories their paths share.
std::size_t likeness(const std::filesystem::path& file, const std::filesystem::path& other) {
    std::size_t shared = 0;
    const std::filesystem::path directory = file.parent_path();
    const std::filesystem::path other_directory = other.parent_path();
    for (auto left = directory.begin(), right = other_directory.begin();
         left != directory.end() && right != other_directory.end() && *left == *right; ++left, ++right) {
        ++shared;
    }
    constexpr std::size_t kSameName = 1U << 16U;
    return shared + (file.stem() == other.stem() ? kSameName : 0);
}

} // namespace

std::vector<std::string> split_command(std::string_view command) {
    std::vector<std::string> words;
    std::string word;
    bool in_word = false;
    char quote = 0;
    for (std::size_t index = 0; index < command.size(); ++index) {
        const char character = command[index];
        if (quote == '\'') {
            if (character == '\'') {
                quote = 0;
            } else {
                word.push_back(character);
            }
            continue;
        }
        if (character == '\\' && index + 1 < command.size()) {
            word.push_back(command[++index]);
            in_word = true;
            continue;
        }
        if (quote == '"') {
            if (character == '"') {
                quote = 0;
            } else {
                word.push_back(character);
            }
            continue;
        }
        if (character == '\'' || character == '"') {
            quote = character;
            in_word = true;
            continue;
        }
        if (character == ' ' || character == '\t' || character == '\n' || character == '\r') {
            if (in_word) {
                words.push_back(std::move(word));
                word.clear();
                in_word = false;
            }
            continue;
        }
        word.push_back(character);
        in_word = true;
    }
    if (in_word) {
        words.push_back(std::move(word));
    }
    return words;
}

namespace {

enum class Borrowing : std::uint8_t { None, C, Cpp };

// The flags that a command, compiler first, gives for reading the text.
std::vector<std::string> written_flags(const std::vector<std::string>& arguments,
                                       const std::filesystem::path& directory, Borrowing borrowing) {
    std::vector<std::string> kept;
    for (std::size_t index = 1; index < arguments.size(); ++index) {
        const std::string_view argument = arguments[index];
        const bool has_next = index + 1 < arguments.size();
        if (argument == "--") {
            break; // only inputs follow
        }
        // A nearby command may supply include paths and macros to an unlisted
        // source, but a C standard cannot select a C++ dialect or vice versa.
        if (borrowing != Borrowing::None &&
            (argument.starts_with("-std=") || argument.starts_with("--std=") || (argument == "--std" && has_next))) {
            const std::string_view standard = argument == "--std" ? std::string_view(arguments[index + 1]) : argument;
            if (standard.contains("++") != (borrowing == Borrowing::Cpp)) {
                if (argument == "--std") {
                    ++index;
                }
                continue;
            }
        }
        if (one_of(argument, kDroppedWithValue)) {
            ++index;
            continue;
        }
        if (one_of(argument, kPathFlags) || one_of(argument, kValueFlags)) {
            if (has_next) {
                kept.emplace_back(argument);
                kept.push_back(one_of(argument, kPathFlags) ? absolute(arguments[index + 1], directory)
                                                            : arguments[index + 1]);
                ++index;
            }
            continue;
        }
        if (one_of(argument, kKeptWithValue) || argument == "--sysroot") {
            if (has_next) {
                kept.emplace_back(argument);
                kept.push_back(argument == "--sysroot" ? absolute(arguments[index + 1], directory)
                                                       : arguments[index + 1]);
                ++index;
            }
            continue;
        }
        const auto joined_path =
            std::ranges::find_if(kPathFlags, [argument](std::string_view flag) { return argument.starts_with(flag); });
        if (joined_path != kPathFlags.end()) {
            kept.push_back(std::string(*joined_path) + absolute(argument.substr(joined_path->size()), directory));
            continue;
        }
        if (argument.starts_with("--sysroot=")) {
            kept.push_back("--sysroot=" + absolute(argument.substr(std::string_view("--sysroot=").size()), directory));
            continue;
        }
        if (passed_on(argument)) {
            kept.emplace_back(argument);
        }
    }
    return kept;
}

// Those, and after them the ones the command hands on with `-Wp,` and
// `-Xpreprocessor`, handed on again: Clang reads them after all others.
std::vector<std::string> collect_flags(const std::vector<std::string>& arguments,
                                       const std::filesystem::path& directory, Borrowing borrowing) {
    std::vector<std::string> kept = written_flags(arguments, directory, borrowing);
    std::vector<std::string> handed = driver::handed_options(arguments).preprocessing;
    handed.insert(handed.begin(), "clang++");
    for (std::string& flag : written_flags(handed, directory, Borrowing::None)) {
        kept.emplace_back("-Xpreprocessor");
        kept.push_back(std::move(flag));
    }
    return kept;
}

// The option handed on that the editor does not hand on again although the
// program may read otherwise or be compiled otherwise with it, or nothing.
std::optional<std::string> unpassed_handed_option(const std::vector<std::string>& arguments) {
    const driver::HandedOptions handed = driver::handed_options(arguments);
    if (handed.other.has_value()) {
        return handed.other->option;
    }
    for (std::size_t index = 0; index < handed.preprocessing.size();
         index += 1 + driver::separate_values(handed.preprocessing[index])) {
        const std::string& option = handed.preprocessing[index];
        if (!begins_with_one_of(option, kHandedOn) && !begins_with_one_of(option, kPrintingFlags)) {
            return option;
        }
    }
    return std::nullopt;
}

} // namespace

std::vector<std::string> reading_flags(const std::vector<std::string>& arguments,
                                       const std::filesystem::path& directory) {
    return collect_flags(arguments, directory, Borrowing::None);
}

std::vector<std::string> language_selection(const std::vector<std::string>& arguments,
                                            const std::filesystem::path& directory, const std::filesystem::path& file) {
    std::vector<const char*> argv;
    argv.reserve(arguments.size());
    for (const std::string& argument : arguments) {
        argv.push_back(argument.c_str());
    }
    const driver::Options options = driver::parse(static_cast<int>(argv.size()), argv.data());
    for (std::size_t at = 0; at < options.positional.size(); ++at) {
        if (std::filesystem::path(absolute(options.arguments[options.positional[at]], directory)) != file) {
            continue;
        }
        if (!options.positional_type[at].empty()) {
            return {"-x", options.positional_type[at]};
        }
        break;
    }
    // Given anywhere, each selects a language for every input no `-x` selects
    // one for, `-ObjC` over `-ObjC++`, as in Clang.
    bool objective_c = false;
    bool objective_cpp = false;
    for (std::size_t at = 0; at < options.arguments.size(); ++at) {
        if (!options.option_value[at]) {
            objective_c = objective_c || options.arguments[at] == "-ObjC";
            objective_cpp = objective_cpp || options.arguments[at] == "-ObjC++";
        }
    }
    if (objective_c) {
        return {"-ObjC"};
    }
    if (objective_cpp) {
        return {"-ObjC++"};
    }
    if (file.extension() == ".c" && driver::is_c_standard(options.standard)) {
        return {"-x", "c"};
    }
    return {};
}

std::optional<std::string> unpassed_option(const std::vector<std::string>& arguments,
                                           const std::filesystem::path& directory, const std::string& driver) {
    constexpr std::string_view kDriver = "--cppl-clang=";
    if (const std::optional<std::string> handed = unpassed_handed_option(arguments)) {
        return "'-Wp,' or '-Xpreprocessor' passes '" + *handed + "' on to the compiler, and the editor does not";
    }
    for (std::size_t index = 1; index < arguments.size(); ++index) {
        const std::string_view argument = arguments[index];
        if (argument == "--") {
            break; // only inputs follow
        }
        // An option handed to Clang's frontend unread by its driver, such as
        // `-Xclang -triple`, or to the compile of one architecture alone.
        if (argument == "-Xclang" || argument.starts_with("-Xarch_")) {
            return "'" + std::string(argument) + "' passes options on to the compiler that the editor does not";
        }
        // An `-f` option may change what the text means, as
        // `-fno-access-control` or `-fno-elide-constructors` do; one the
        // editor neither passes on nor knows to be about code generation
        // alone leaves the document unverified rather than read otherwise.
        if (argument.starts_with("-f") && !passed_on(argument) && !ignorable_flag(argument)) {
            return "'" + std::string(argument) +
                   "' may change how the program reads, and the editor does not pass it on";
        }
        // Options the build reads from a file the editor does not read.
        if (argument.starts_with("@")) {
            return "it reads options from the response file '" + std::string(argument.substr(1)) + "'";
        }
        if (argument == "--config" || argument.starts_with("--config=") || argument.starts_with("--config-user-dir=") ||
            argument.starts_with("--config-system-dir=")) {
            return "'" + std::string(argument) + "' selects a configuration file of options the editor does not read";
        }
        // Another driver may compile for another target than the editor's,
        // by its name alone (`i686-linux-gnu-clang++`).
        if (argument.starts_with(kDriver)) {
            const std::string named(argument.substr(kDriver.size()));
            if (named != driver && absolute(named, directory) != normal(driver).string()) {
                std::string reason = "it is compiled by the Clang driver '" + named;
                reason += "', and the editor compiles with '";
                reason += driver;
                reason += "'";
                return reason;
            }
        }
    }
    return std::nullopt;
}

std::vector<std::string> imported_interfaces(const std::vector<std::string>& arguments,
                                             const std::filesystem::path& directory) {
    constexpr std::string_view kImport = "--cppl-import-interface=";
    std::vector<std::string> interfaces;
    for (std::size_t index = 1; index < arguments.size(); ++index) {
        const std::string_view argument = arguments[index];
        if (argument.starts_with(kImport) && argument.size() > kImport.size()) {
            interfaces.push_back(absolute(argument.substr(kImport.size()), directory));
        }
    }
    return interfaces;
}

const CompileCommands::Database* CompileCommands::database_at(const std::filesystem::path& file) {
    std::error_code error;
    const std::filesystem::file_time_type written = std::filesystem::last_write_time(file, error);
    if (error) {
        databases_.erase(file);
        return nullptr;
    }
    if (const auto known = databases_.find(file); known != databases_.end() && known->second.written == written) {
        return &known->second;
    }
    const std::uintmax_t size = std::filesystem::file_size(file, error);
    std::ifstream stream(file, std::ios::binary);
    if (error || size > kMaxDatabase || !stream) {
        return nullptr;
    }
    std::ostringstream text;
    text << stream.rdbuf();

    Database database;
    database.written = written;
    try {
        const json::Value parsed = json::parse(text.str());
        if (parsed.is_array()) {
            for (const json::Value& entry : parsed.as_array()) {
                const std::optional<std::string> source = entry.find_string("file");
                const std::optional<std::string> directory = entry.find_string("directory");
                if (!source.has_value() || !directory.has_value()) {
                    continue;
                }
                const std::filesystem::path in = normal(*directory);
                database.entries.push_back(Entry{absolute(*source, in), in, read_arguments(entry)});
            }
        }
    } catch (const json::Error&) {
        // A database a build tool is still writing, or a malformed one, gives
        // no flags; the next request reads it again.
        return nullptr;
    }
    return &(databases_[file] = std::move(database));
}

std::vector<std::filesystem::path> CompileCommands::listed_under(const std::filesystem::path& root) {
    std::vector<std::filesystem::path> files;
    std::set<std::filesystem::path> seen;
    for (const std::filesystem::path& candidate :
         {root / "compile_commands.json", root / "build" / "compile_commands.json"}) {
        if (const Database* database = database_at(normal(candidate))) {
            for (const Entry& entry : database->entries) {
                if (seen.insert(entry.file).second) {
                    files.push_back(entry.file);
                }
            }
        }
    }
    return files;
}

const CompileCommands::Entry* CompileCommands::entry_for(const std::string& path) {
    if (path.empty() || !std::filesystem::path(path).is_absolute()) {
        return nullptr; // not a file on disk, so in no build
    }
    const std::filesystem::path file = normal(path);
    for (std::filesystem::path directory = file.parent_path();; directory = directory.parent_path()) {
        for (const std::filesystem::path& candidate :
             {directory / "compile_commands.json", directory / "build" / "compile_commands.json"}) {
            const Database* database = database_at(candidate);
            if (database == nullptr || database->entries.empty()) {
                continue;
            }
            const Entry* chosen = &database->entries.front();
            std::size_t best = likeness(file, chosen->file);
            for (const Entry& entry : database->entries) {
                if (entry.file == file) {
                    chosen = &entry;
                    break;
                }
                if (const std::size_t score = likeness(file, entry.file); score > best) {
                    chosen = &entry;
                    best = score;
                }
            }
            return chosen;
        }
        if (directory == directory.parent_path() || directory.empty()) {
            return nullptr;
        }
    }
}

std::vector<std::string> CompileCommands::flags_for(const std::string& path) {
    const Entry* entry = entry_for(path);
    if (entry == nullptr) {
        return {};
    }
    if (normal(path) != entry->file) {
        if (path.ends_with(".c") || path.ends_with(".m")) {
            auto flags = collect_flags(entry->arguments, entry->directory, Borrowing::C);
            if (path.ends_with(".c") && driver::is_c_standard(driver::selected_standard(flags))) {
                flags.insert(flags.end(), {"-x", "c"});
            }
            return flags;
        }
        if (driver::is_source_path(path) || driver::is_objective_cpp_path(path)) {
            return collect_flags(entry->arguments, entry->directory, Borrowing::Cpp);
        }
    }
    std::vector<std::string> flags = reading_flags(entry->arguments, entry->directory);
    const std::vector<std::string> selection = language_selection(entry->arguments, entry->directory, entry->file);
    if (selection.empty() && normal(path) != entry->file && path.ends_with(".h")) {
        // A shared .h has no language of its own. Use the including source's
        // implicit language just as we would use its explicit -x.
        const std::string source = entry->file.string();
        if (source.ends_with(".c")) {
            flags.insert(flags.end(), {"-x", "c"});
        } else if (source.ends_with(".m")) {
            flags.insert(flags.end(), {"-x", "objective-c"});
        } else if (driver::is_objective_cpp_path(source)) {
            flags.insert(flags.end(), {"-x", "objective-c++"});
        }
    }
    flags.insert(flags.end(), selection.begin(), selection.end());
    return flags;
}

std::vector<std::string> CompileCommands::interfaces_for(const std::string& path) {
    const Entry* entry = entry_for(path);
    return entry == nullptr ? std::vector<std::string>{} : imported_interfaces(entry->arguments, entry->directory);
}

std::optional<std::string> CompileCommands::unpassed_option_for(const std::string& path, const std::string& driver) {
    const Entry* entry = entry_for(path);
    return entry == nullptr ? std::nullopt : unpassed_option(entry->arguments, entry->directory, driver);
}

} // namespace cppl::lsp
