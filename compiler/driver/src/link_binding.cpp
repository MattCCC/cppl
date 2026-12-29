#include "link_binding.hpp"

#include "arguments.hpp"
#include "cppl/artifact/interface.hpp"
#include "cppl/driver/archive.hpp"
#include "cppl/driver/options.hpp"
#include "cppl/obligations/trust.hpp"
#include "cppl/source/digest.hpp"
#include "interface_io.hpp"
#include "native_files.hpp"
#include "shared_definitions.hpp"

#include <algorithm>
#include <array>
#include <cstddef>
#include <expected>
#include <filesystem>
#include <iostream>
#include <map>
#include <optional>
#include <ostream>
#include <set>
#include <string>
#include <string_view>
#include <system_error>
#include <utility>
#include <vector>

namespace cppl::driver::detail {
namespace {

// BIND-005/008. A linker script, alias or wrapper can change the target of
// a call without changing a single definition in the input symbol tables.
// Check each contiguous group of forwarded words as linker arguments.
std::optional<std::string_view> unsupported_word(const std::vector<std::string_view>& words);

std::optional<std::string_view> unsupported_linker_argument(const Options& options) {
    constexpr std::string_view forward = "--for-linker=";
    std::vector<std::string_view> words;
    for (std::size_t index = 0; index < options.arguments.size(); index += option_span(options, index)) {
        std::string_view option = options.arguments[index];
        if (option.starts_with("-Wl,")) {
            option.remove_prefix(4);
            while (true) {
                const std::size_t comma = option.find(',');
                words.push_back(option.substr(0, comma));
                if (comma == std::string_view::npos) {
                    break;
                }
                option.remove_prefix(comma + 1);
            }
        } else if (option == "-Xlinker" || option == "--for-linker" || option == "-z") {
            if (option_span(options, index) != 2) {
                return option;
            }
            if (option == "-z") {
                words.push_back(option);
            }
            words.push_back(options.arguments[index + 1]);
        } else if (option.starts_with(forward)) {
            words.push_back(option.substr(forward.size()));
        } else if (option.starts_with("-T") || option.starts_with("-Xarch_") || option.starts_with("-Xlinker") ||
                   option.starts_with("-Zlinker-input") || option.starts_with("-alias") ||
                   option.starts_with("-multiply_defined") || option == "-r" || option == "-flat_namespace" ||
                   option == "-interposable" || option == "-undefined" || option == "-dylib_file" ||
                   option == "-filelist" || option.starts_with("-z")) {
            return option;
        } else if (!words.empty()) {
            if (const auto unsupported = unsupported_word(words)) {
                return unsupported;
            }
            words.clear();
        }
    }
    return unsupported_word(words);
}

std::optional<std::string_view> unsupported_word(const std::vector<std::string_view>& words) {
    constexpr auto flags = std::to_array<std::string_view>({
        "--as-needed",
        "--no-as-needed",
        "--start-group",
        "--end-group",
        "-Bstatic",
        "-Bdynamic",
        "--gc-sections",
        "--no-gc-sections",
        "--build-id",
        "--strip-all",
        "--strip-debug",
        "-s",
        "-S",
        "--no-undefined",
        "--fatal-warnings",
        "--no-fatal-warnings",
        "--enable-new-dtags",
        "--disable-new-dtags",
        "-dead_strip",
        "-dead_strip_dylibs",
        "-fatal_warnings",
        "-pie",
        "-no_pie",
        "-headerpad_max_install_names",
    });
    constexpr auto with_path = std::to_array<std::string_view>({
        "-rpath",
        "--rpath",
        "-rpath-link",
        "--rpath-link",
        "-soname",
        "--soname",
        "-install_name",
        "--version-script",
        "-map",
        "-Map",
        "--Map",
        "-L",
        "-F",
        "-framework",
        "-syslibroot",
        "-compatibility_version",
        "-current_version",
        "-exported_symbols_list",
        "-unexported_symbols_list",
    });
    constexpr auto joined = std::to_array<std::string_view>({
        "-rpath=",
        "--rpath=",
        "-rpath-link=",
        "--rpath-link=",
        "-soname=",
        "--soname=",
        "--version-script=",
        "--build-id=",
        "--hash-style=",
        "-Map=",
        "--Map=",
        "--threads=",
        "--color-diagnostics=",
    });
    constexpr auto policies = std::to_array<std::string_view>({"relro", "now", "noexecstack", "defs"});
    for (std::size_t index = 0; index < words.size(); ++index) {
        const std::string_view word = words[index];
        if (std::ranges::contains(flags, word) ||
            std::ranges::any_of(joined, [word](std::string_view prefix) { return word.starts_with(prefix); })) {
            continue;
        }
        if (word != "-z" && !std::ranges::contains(with_path, word)) {
            return word;
        }
        if (++index == words.size()) {
            return word;
        }
        const std::string_view value = words[index];
        if (word == "-z") {
            if (!std::ranges::contains(policies, value)) {
                return value;
            }
        } else if (value.empty() || value.starts_with('-') ||
                   (value.starts_with('@') && !value.starts_with("@rpath/") && !value.starts_with("@loader_path/") &&
                    !value.starts_with("@executable_path/"))) {
            return value;
        }
    }
    return std::nullopt;
}

// An input of a link, with what binding needs of it.
struct LinkInput {
    LinkedInput file;
    SymbolTable symbols;
    bool checked = false; // compiled here or described by a bound interface
    // Every archive member is checked for redirects. Its individual symbols
    // are needed only when an interface binds the archive (BIND-002).
    std::optional<ArchiveContent> archive;
    std::vector<SymbolTable> member_symbols;
    // Borrowed from a compiled unit or the bound interface. Read only
    // after binding.interfaces has reached its final size.
    const artifact::Definitions* definitions = nullptr;
};

std::string short_digest(const source::Digest& digest) {
    return digest.to_short_hex(16);
}

// Every input the link names as a file, read; or why one cannot be. An object
// the command compiled itself, one of `compiled`, is named by its source.
std::expected<std::vector<LinkInput>, std::string> link_inputs(const Options& options, SymbolReader& symbols,
                                                               const std::vector<CompiledInput>& compiled) {
    std::vector<LinkInput> inputs;
    for (const std::size_t index : options.positional) {
        const std::string& file = options.arguments[index];
        const auto own = std::ranges::find(compiled, index, &CompiledInput::argument);
        const std::string& argument = own != compiled.end() ? own->source : file;
        const std::string named = "the input '" + argument + "' of this link cannot be checked: ";
        const std::expected<NativeKind, std::string> kind = native_kind(file);
        if (!kind) {
            return std::unexpected(named + kind.error());
        }
        const std::optional<source::Digest> digest = digest_of_regular_file(file, kMaxNativeBytes);
        if (!digest.has_value()) {
            return std::unexpected(named + "it cannot be read whole");
        }
        std::expected<SymbolTable, std::string> defined = symbols.defined(file, *kind);
        if (!defined) {
            return std::unexpected(named + defined.error());
        }
        inputs.push_back(LinkInput{LinkedInput{argument, *digest, *kind},
                                   std::move(*defined),
                                   own != compiled.end(),
                                   std::nullopt,
                                   {},
                                   own != compiled.end() ? &own->definitions : nullptr});
        if (*kind == NativeKind::Archive) {
            auto content = symbols.members(file);
            if (!content) {
                return std::unexpected(named + content.error());
            }
            if (!(content->digest == *digest)) {
                return std::unexpected(named + "it changed while it was read");
            }
            for (const ArchiveMember& member : content->members) {
                const auto member_kind = native_kind(member.copy);
                if (!member_kind || *member_kind != NativeKind::Object) {
                    return std::unexpected(
                        "the member '" + artifact::displayed(member.name) + "' of '" + argument +
                        "' cannot be checked: " + (member_kind ? "it is not an object" : member_kind.error()));
                }
            }
            inputs.back().archive = std::move(*content);
        }
    }
    return inputs;
}

// A weak or inline definition gets no record of its own (BIND-001), yet
// another function in that unit can have been proved using it. The native
// symbol table cannot establish that a strong replacement preserves the
// proof. Check both orders, including units compiled by this command.
std::optional<std::string> strong_replacement(const std::vector<LinkInput>& inputs) {
    std::map<std::string_view, std::size_t> replaceable;
    for (std::size_t index = 0; index < inputs.size(); ++index) {
        if (!inputs[index].checked) {
            continue;
        }
        for (const auto& [symbol, definition] : inputs[index].symbols) {
            if (definition == Definition::Replaceable) {
                replaceable.emplace(symbol, index);
            }
        }
    }
    for (const LinkInput& input : inputs) {
        for (const auto& [symbol, definition] : input.symbols) {
            if (definition != Definition::Strong) {
                continue;
            }
            const auto found = replaceable.find(symbol);
            if (found != replaceable.end()) {
                return "the replaceable symbol '" + artifact::displayed(symbol) + "' of '" +
                       inputs[found->second].file.argument + "' has a strong definition in '" + input.file.argument +
                       "' that may replace code used by a proof. Link a single implementation";
            }
        }
    }
    return std::nullopt;
}

// The input of the link an interface describes: the object one unit compiled
// to, or the library a library's interface names (SPEC.md BIND-004).
std::optional<std::size_t> described_input(const artifact::Interface& recorded, const std::vector<LinkInput>& inputs) {
    for (std::size_t index = 0; index < inputs.size(); ++index) {
        const LinkedInput& file = inputs[index].file;
        const bool library = file.kind == NativeKind::Archive || file.kind == NativeKind::SharedLibrary;
        if (recorded.library.has_value() ? library && file.digest == recorded.library->digest
                                         : file.kind == NativeKind::Object && recorded.objects.size() == 1 &&
                                               file.digest == recorded.objects.front().digest) {
            return index;
        }
    }
    return std::nullopt;
}

std::string undescribed(const std::string& origin, const artifact::Interface& recorded) {
    const std::string what = recorded.library.has_value() ? "library" : "object";
    const artifact::BoundFile& bound = recorded.library.has_value() ? *recorded.library : recorded.objects.front();
    return "verification interface '" + origin + "' is bound to the " + what + " '" + artifact::displayed(bound.path) +
           "' (" + short_digest(bound.digest) + "), and no input of this link is that " + what +
           ": it was rebuilt, replaced or not linked";
}

// Read each member's definitions once and check that each is an object
// the interface names (SPEC.md BIND-002).
std::optional<std::string> read_members(LinkInput& input, const BoundInterface& bound, SymbolReader& symbols) {
    const std::string& argument = input.file.argument;
    if (!input.archive.has_value()) {
        return "the archive '" + argument + "' has no members that were read";
    }
    const ArchiveContent& archive = *input.archive;
    if (input.member_symbols.empty()) {
        std::vector<SymbolTable> tables;
        for (const ArchiveMember& member : archive.members) {
            const std::string of =
                "the member '" + artifact::displayed(member.name) + "' of '" + argument + "' cannot be checked: ";
            std::expected<SymbolTable, std::string> defined = symbols.defined(member.copy, NativeKind::Object);
            if (!defined) {
                return of + defined.error();
            }
            tables.push_back(std::move(*defined));
        }
        input.member_symbols = std::move(tables);
    }
    for (const ArchiveMember& member : archive.members) {
        const bool named = std::ranges::any_of(bound.recorded.objects, [&member](const artifact::BoundFile& file) {
            return file.digest == member.digest;
        });
        if (!named) {
            return "the archive '" + argument + "' holds the member '" + artifact::displayed(member.name) + "' (" +
                   short_digest(member.digest) + "), which is none of the objects verification interface '" +
                   bound.origin + "' names it was built from";
        }
    }
    return std::nullopt;
}

// Why a record bound to an archive is not bound to one member of it: the
// member it names is not there, does not define its symbol as code, or is not
// the only member defining it, so the link could take another (SPEC.md
// BIND-002, BIND-005, BIND-006). `name` names the record, and `argument` the
// archive, whose members `member_symbols` holds the symbols of, in order.
std::optional<std::string> member_problem(const artifact::Entry& entry, const ArchiveContent& archive,
                                          const std::vector<SymbolTable>& member_symbols, const std::string& argument,
                                          const std::string& name) {
    const std::vector<ArchiveMember>& members = archive.members;
    const auto bound =
        std::ranges::find_if(members, [&entry](const ArchiveMember& member) { return member.digest == entry.object; });
    if (bound == members.end()) {
        return name + " is bound to the object " + short_digest(entry.object) + ", which '" + argument +
               "' holds no member of";
    }
    const auto index = static_cast<std::size_t>(bound - members.begin());
    const std::string symbol = "the symbol '" + artifact::displayed(entry.linkage) + "' of the member '" +
                               artifact::displayed(bound->name) + "' of '" + argument + "'";
    const auto defined = member_symbols[index].find(entry.linkage);
    if (defined == member_symbols[index].end() || defined->second != Definition::Strong) {
        return name + " is bound to " + symbol + ", which does not define it as code";
    }
    for (std::size_t other = 0; other < members.size(); ++other) {
        if (other != index && member_symbols[other].contains(entry.linkage)) {
            std::string problem = name;
            problem += " is bound to ";
            problem += symbol;
            problem += ", and its member '";
            problem += artifact::displayed(members[other].name);
            problem += "' defines it too, so the link may take that one";
            return problem;
        }
    }
    return std::nullopt;
}

// Why the input a record is bound to does not define the record's symbol once,
// as code, in an archive in the member it is bound to (SPEC.md BIND-002,
// BIND-005). A shared library's own link bound the records of the functions it
// does not export, whose symbols no other module sees. `name` names the record.
std::optional<std::string> definition_problem(const artifact::Entry& entry, const LinkInput& bound,
                                              const std::string& name) {
    const std::string& argument = bound.file.argument;
    if (!entry.exported) {
        if (bound.file.kind != NativeKind::SharedLibrary) {
            return name + " is marked unexported, and '" + argument + "' is not a shared library";
        }
        return std::nullopt;
    }
    const std::string symbol = "the symbol '" + artifact::displayed(entry.linkage) + "'";
    const auto defined = bound.symbols.find(entry.linkage);
    if (defined == bound.symbols.end()) {
        return name + " is bound to " + symbol + ", which '" + argument + "' does not define";
    }
    if (defined->second != Definition::Strong) {
        return name + " is bound to " + symbol + ", which '" + argument + "' does not define once, as code";
    }
    if (bound.archive.has_value()) {
        return member_problem(entry, *bound.archive, bound.member_symbols, argument, name);
    }
    return std::nullopt;
}

// A record an imported interface holds, and the input it is bound to.
struct HeldRecord {
    const artifact::Entry* entry = nullptr;
    std::size_t input = 0;
    std::string origin;
};

} // namespace

std::optional<std::string> output_spelling_problem(const Options& options) {
    for (std::size_t index = 0; index < options.arguments.size(); ++index) {
        if (index < options.option_value.size() && options.option_value[index]) {
            continue;
        }
        const std::string& argument = options.arguments[index];
        // `-o` joined to its value, or `--output`: the output is named in one
        // spelling only, so the file bound is the file written.
        if (argument.starts_with("--output") || (argument.starts_with("-o") && argument != "-o" &&
                                                 !argument.starts_with("-obj") && !argument.starts_with("-offload"))) {
            return "this command names its output as '" + argument + "'; name it as '-o <file>'";
        }
    }
    return std::nullopt;
}

std::expected<std::filesystem::path, std::string> object_written(const Options& options) {
    bool compiles = false;
    for (std::size_t index = 0; index < options.arguments.size(); ++index) {
        if (index < options.option_value.size() && options.option_value[index]) {
            continue;
        }
        const std::string& argument = options.arguments[index];
        if (argument == "-S" || argument == "-fsyntax-only") {
            return std::unexpected("this command writes no object: it stops at '" + argument + "'");
        }
        if (argument == "-c") {
            compiles = true;
        }
    }
    if (const std::optional<std::string> problem = output_spelling_problem(options)) {
        return std::unexpected(*problem);
    }
    if (!compiles) {
        return std::unexpected("this command links what it compiles; compile the unit with '-c', and bind what it "
                               "links when cppl links it");
    }
    if (options.output == "-") {
        return std::unexpected("this command writes its object to standard output");
    }
    const std::filesystem::path object =
        options.output.empty()
            ? std::filesystem::path(std::filesystem::path(options.inputs.front().path).stem().string() + ".o")
            : std::filesystem::path(options.output);
    std::error_code error;
    const std::filesystem::path absolute = std::filesystem::absolute(object, error);
    if (error) {
        return std::unexpected("the object '" + object.string() + "' has no absolute path");
    }
    return absolute.lexically_normal();
}

std::vector<artifact::Dependency> relied_records(const obligations::TrustClosure& closure) {
    std::vector<artifact::Dependency> records;
    for (const obligations::ClaimClosure& claim : closure.claims) {
        for (const obligations::ImportedDependency& imported : claim.imported) {
            records.push_back(artifact::Dependency{imported.symbol, imported.entry});
            records.insert(records.end(), imported.depends.begin(), imported.depends.end());
        }
    }
    return records;
}

std::expected<void, std::string> bind_to_object(artifact::Interface& recorded, const std::filesystem::path& object,
                                                SymbolReader& symbols) {
    const std::string named = "the object '" + object.string() + "' this command wrote";
    const std::expected<NativeKind, std::string> kind = native_kind(object);
    if (!kind) {
        return std::unexpected(named + " cannot be bound: " + kind.error());
    }
    if (*kind != NativeKind::Object) {
        return std::unexpected(named + " is not an object");
    }
    const std::optional<source::Digest> digest = digest_of_regular_file(object, kMaxNativeBytes);
    if (!digest.has_value()) {
        return std::unexpected(named + " cannot be read whole");
    }
    const std::expected<SymbolTable, std::string> defined = symbols.defined(object, *kind);
    if (!defined) {
        return std::unexpected(named + " cannot be bound: " + defined.error());
    }
    // A function the object does not define once, as code, has no one
    // definition a link is sure to use: an inline function or a template
    // instantiation each unit using it defines, a weak definition, an
    // indirect one. Its record is not written, so no other unit relies on it;
    // each unit that defines such a function verifies its own copy.
    std::vector<artifact::Entry> bound;
    for (artifact::Entry& entry : recorded.entries) {
        if (entry.linkage.empty()) {
            return std::unexpected("the record of '" + entry.name +
                                   "' cannot be bound: Clang gives its function no native symbol");
        }
        const auto found = defined->find(entry.linkage);
        if (found == defined->end() || found->second != Definition::Strong) {
            continue;
        }
        entry.object = *digest;
        bound.push_back(std::move(entry));
    }
    recorded.entries = std::move(bound);
    recorded.objects = {artifact::BoundFile{*digest, object.string()}};
    return {};
}

std::expected<LinkBinding, std::vector<std::string>> validate_link(const Options& options, SymbolReader& symbols,
                                                                   const std::vector<CompiledInput>& compiled) {
    std::vector<std::string> failures;
    // What a response file holds is linked and never seen here.
    for (const std::string& argument : options.arguments) {
        if (argument.starts_with('@')) {
            return std::unexpected(std::vector<std::string>{
                "this link reads arguments from the response file '" + argument +
                "', and the records it imports are bound only to inputs it names on its command line"});
        }
    }
    if (const auto unsupported = unsupported_linker_argument(options)) {
        return std::unexpected(std::vector<std::string>{
            "cannot validate implementation binding with linker argument '" + std::string(*unsupported) +
            "': the calls must resolve to the definitions checked in the link inputs"});
    }
    std::expected<std::vector<LinkInput>, std::string> inputs = link_inputs(options, symbols, compiled);
    if (!inputs) {
        return std::unexpected(std::vector<std::string>{inputs.error()});
    }

    LinkBinding binding;
    binding.compiled = compiled.size();
    for (const LinkInput& input : *inputs) {
        binding.inputs.push_back(input.file);
    }
    for (const std::string& path : options.import_interfaces) {
        std::expected<artifact::Interface, std::string> recorded = read_interface_file(path);
        if (!recorded) {
            failures.push_back("cannot use verification interface '" + path + "': " + recorded.error());
            continue;
        }
        const std::optional<std::size_t> input = described_input(*recorded, *inputs);
        if (!input.has_value()) {
            failures.push_back(undescribed(path, *recorded));
            continue;
        }
        const auto& prior =
            binding.interfaces.empty() ? recorded->configuration : binding.interfaces.front().recorded.configuration;
        if (!same_target_abi(prior, recorded->configuration)) {
            failures.push_back("cannot bind verification interface '" + path +
                               "' with a different or unknown target ABI (SPEC.md TUBOUND-005)");
            continue;
        }
        BoundInterface bound{path, std::move(*recorded), *input};
        if ((*inputs)[*input].file.kind == NativeKind::Archive) {
            if (const std::optional<std::string> problem = read_members((*inputs)[*input], bound, symbols)) {
                failures.push_back(*problem);
                continue;
            }
        }
        (*inputs)[*input].checked = true;
        binding.interfaces.push_back(std::move(bound));
    }

    // Every record the imported interfaces hold, each checked however many of
    // them hold it, and the set of them by symbol and identity. Digests have no
    // order, so a record is keyed by its identity's text.
    std::vector<HeldRecord> held;
    std::set<std::pair<std::string, std::string>> holds;
    for (const BoundInterface& bound : binding.interfaces) {
        for (const artifact::Entry& entry : bound.recorded.entries) {
            held.push_back(HeldRecord{&entry, bound.input, bound.origin});
            holds.emplace(entry.symbol, artifact::identify(entry).to_hex());
        }
    }

    // Each record is defined, by its symbol, by the input it is bound to, in
    // an archive by the member it is bound to, and by no other input or member
    // of the link, which could be bound to in its place (SPEC.md BIND-002,
    // BIND-005, BIND-006).
    for (const HeldRecord& record : held) {
        const LinkInput& bound = (*inputs)[record.input];
        const std::string& argument = bound.file.argument;
        const std::string name =
            "the record of '" + artifact::displayed(record.entry->name) + "' in '" + record.origin + "'";
        if (const std::optional<std::string> problem = definition_problem(*record.entry, bound, name)) {
            failures.push_back(*problem);
            continue;
        }
        bool alone = true;
        for (std::size_t other = 0; other < inputs->size(); ++other) {
            if (other != record.input && (*inputs)[other].symbols.contains(record.entry->linkage)) {
                alone = false;
                std::string problem = name + " is bound to the symbol '";
                problem += artifact::displayed(record.entry->linkage);
                problem += "' of '" + argument + "', and '";
                problem += (*inputs)[other].file.argument;
                problem += "' defines it too, so the link may bind it there";
                failures.push_back(std::move(problem));
            }
        }
        if (alone) {
            binding.records.push_back(BoundRecord{
                record.entry->name, record.entry->symbol, record.entry->linkage, artifact::identify(*record.entry),
                argument, bound.file.digest, bound.file.kind == NativeKind::SharedLibrary, record.entry->exported});
        }
    }

    // Each record a claim of a linked unit rests on is held by an interface
    // of this link (SPEC.md BIND-004). A unit this command compiled was
    // verified against the interfaces as they were read then, so one replaced
    // since holds another record, and is refused here.
    std::set<std::pair<std::string, std::string>> relied;
    const auto rest = [&](const std::string& unit, const std::vector<artifact::Dependency>& records) {
        for (const artifact::Dependency& record : records) {
            if (!relied.emplace(record.symbol, record.entry.to_hex()).second) {
                continue;
            }
            if (!holds.contains({record.symbol, record.entry.to_hex()})) {
                failures.push_back("the claims of '" + unit + "' rest on the record of '" +
                                   artifact::displayed(record.symbol) + "', entry " + short_digest(record.entry) +
                                   ", and no interface this link imports binds that record to an input it links");
                continue;
            }
            ++binding.relied;
        }
    };
    for (const BoundInterface& bound : binding.interfaces) {
        rest(bound.origin, bound.recorded.relies);
    }
    for (const CompiledInput& unit : compiled) {
        rest(unit.source, unit.relies);
    }
    if (!failures.empty()) {
        return std::unexpected(std::move(failures));
    }
    if (const auto problem = strong_replacement(*inputs)) {
        return std::unexpected(std::vector<std::string>{*problem});
    }
    DefinitionIndex definitions;
    for (const BoundInterface& bound : binding.interfaces) {
        (*inputs)[bound.input].definitions = &bound.recorded.definitions;
        if (auto problem = definitions.include(bound.origin, bound.recorded.definitions)) {
            return std::unexpected(std::vector<std::string>{*problem});
        }
    }
    for (const CompiledInput& unit : compiled) {
        if (auto problem = definitions.include(unit.source, unit.definitions)) {
            return std::unexpected(std::vector<std::string>{*problem});
        }
    }
    // A copy in a named native input can win even if it is weak. If
    // another unit recorded the symbol, every input defining it must
    // participate in the comparison above, including unbound archives.
    for (const LinkInput& input : *inputs) {
        for (const auto& [symbol, kind] : input.symbols) {
            if (definitions.contains(symbol) && (!input.definitions || !input.definitions->contains(symbol))) {
                return std::unexpected(std::vector<std::string>{"'" + input.file.argument + "' defines '" +
                                                                artifact::displayed(symbol) +
                                                                "' but has no definition record for comparison. Supply "
                                                                "its verification interface or link a single copy"});
            }
        }
    }
    return binding;
}

std::optional<LinkBinding> validate_or_report(const Options& options, SymbolReader& symbols,
                                              const std::vector<CompiledInput>& compiled) {
    std::expected<LinkBinding, std::vector<std::string>> binding = validate_link(options, symbols, compiled);
    if (binding) {
        return std::move(*binding);
    }
    for (const std::string& failure : binding.error()) {
        std::cerr << "cppl: error: " << failure << "\n";
    }
    std::cerr << "cppl: note: a link relies on a record only where it links the object or library the record is "
                 "bound to (SPEC.md BIND-004)\n";
    return std::nullopt;
}

void print_link_binding(const LinkBinding& binding, std::ostream& out) {
    out << "C++L link binding report\n";
    out << "=========================\n\n";
    out << "Interfaces bound to inputs:  " << binding.interfaces.size() << "\n";
    out << "Records bound:               " << binding.records.size() << "\n";
    for (const BoundRecord& record : binding.records) {
        out << "  bound:                     contract of " << artifact::displayed(record.name) << " ["
            << artifact::displayed(record.symbol) << "], entry " << short_digest(record.identity) << ", to '"
            << record.input << "' (" << short_digest(record.digest)
            << (record.exported ? "), which defines '" : "), which keeps to itself '")
            << artifact::displayed(record.linkage) << "'\n";
    }
    out << "Records relied on:           " << binding.relied << " that the claims of the units "
        << (binding.compiled == 0 ? "with interfaces here" : "compiled here or with interfaces here")
        << " rest on, each bound above\n";
    const auto shared = std::ranges::count_if(binding.records, &BoundRecord::shared);
    if (shared == 0) {
        out << "Loaded implementation:       none relied on is loaded at run time: each is linked into the output\n";
    } else {
        out << "Loaded implementation:       assumed; " << shared
            << " records are bound to shared libraries, and the library loaded at run time is assumed to be the one "
               "bound here (SPEC.md Annex L.5)\n";
    }
    // What the command does not name as a file is linked without being read.
    out << "Unchecked link inputs:       assumed not to define a bound symbol: libraries found with -l, the "
           "toolchain's own, and files passed through -Wl or -Xlinker (TRUST.md TCB-BIND-004)\n";
    out << "Runtime binding:             assumed that no loader or unchecked library redirects a bound call\n";
}

} // namespace cppl::driver::detail
