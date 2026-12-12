#include "link_binding.hpp"

#include "cppl/artifact/interface.hpp"
#include "cppl/driver/options.hpp"
#include "cppl/obligations/trust.hpp"
#include "cppl/source/digest.hpp"
#include "interface_io.hpp"
#include "native_files.hpp"

#include <algorithm>
#include <cstddef>
#include <expected>
#include <filesystem>
#include <optional>
#include <ostream>
#include <set>
#include <string>
#include <system_error>
#include <utility>
#include <vector>

namespace cppl::driver::detail {
namespace {

// An input of a link, as the command names it, with what binding needs of it.
struct LinkInput {
    std::string argument;
    source::Digest digest;
    NativeKind kind = NativeKind::Object;
    SymbolTable symbols;
};

std::string short_digest(const source::Digest& digest) {
    return digest.to_short_hex(16);
}

// Every input the link names as a file, read; or why one cannot be.
std::expected<std::vector<LinkInput>, std::string> link_inputs(const Options& options, SymbolReader& symbols) {
    std::vector<LinkInput> inputs;
    for (const std::size_t index : options.positional) {
        const std::string& argument = options.arguments[index];
        const std::string named = "the input '" + argument + "' of this link cannot be checked: ";
        const std::expected<NativeKind, std::string> kind = native_kind(argument);
        if (!kind) {
            return std::unexpected(named + kind.error());
        }
        const std::optional<source::Digest> digest = digest_of_regular_file(argument, kMaxNativeBytes);
        if (!digest.has_value()) {
            return std::unexpected(named + "it cannot be read whole");
        }
        std::expected<SymbolTable, std::string> defined = symbols.defined(argument, *kind);
        if (!defined) {
            return std::unexpected(named + defined.error());
        }
        inputs.push_back(LinkInput{argument, *digest, *kind, std::move(*defined)});
    }
    return inputs;
}

// The input of the link an interface describes: the object one unit compiled
// to (SPEC.md BIND-004).
std::optional<std::size_t> described_input(const artifact::Interface& recorded, const std::vector<LinkInput>& inputs) {
    if (recorded.library.has_value() || recorded.objects.size() != 1) {
        return std::nullopt;
    }
    for (std::size_t index = 0; index < inputs.size(); ++index) {
        if (inputs[index].kind == NativeKind::Object && inputs[index].digest == recorded.objects.front().digest) {
            return index;
        }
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
        // `-o` joined to its value, or `--output`: the object is named in one
        // spelling only, so the file bound is the file written.
        if (argument.starts_with("--output") || (argument.starts_with("-o") && argument != "-o" &&
                                                 !argument.starts_with("-obj") && !argument.starts_with("-offload"))) {
            return std::unexpected("this command names its output as '" + argument +
                                   "'; name the object as '-o <file>'");
        }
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

std::expected<LinkBinding, std::vector<std::string>> validate_link(const Options& options, SymbolReader& symbols) {
    std::vector<std::string> failures;
    // What a response file holds is linked and never seen here.
    for (const std::string& argument : options.arguments) {
        if (argument.starts_with('@')) {
            return std::unexpected(std::vector<std::string>{
                "this link reads arguments from the response file '" + argument +
                "', and the records it imports are bound only to inputs it names on its command line"});
        }
    }
    std::expected<std::vector<LinkInput>, std::string> inputs = link_inputs(options, symbols);
    if (!inputs) {
        return std::unexpected(std::vector<std::string>{inputs.error()});
    }

    LinkBinding binding;
    std::vector<artifact::Interface> interfaces;
    std::vector<std::size_t> described;
    std::vector<std::string> origins;
    for (const std::string& path : options.import_interfaces) {
        std::expected<artifact::Interface, std::string> recorded = read_interface_file(path);
        if (!recorded) {
            failures.push_back("cannot use verification interface '" + path + "': " + recorded.error());
            continue;
        }
        const std::optional<std::size_t> input = described_input(*recorded, *inputs);
        if (!input.has_value()) {
            failures.push_back("verification interface '" + path + "' is bound to the object '" +
                               artifact::displayed(recorded->objects.front().path) + "' (" +
                               short_digest(recorded->objects.front().digest) +
                               "), and no input of this link is that object: it was rebuilt, replaced or not linked");
            continue;
        }
        interfaces.push_back(std::move(*recorded));
        described.push_back(*input);
        origins.push_back(path);
    }
    binding.interfaces = interfaces.size();

    // Every record the imported interfaces hold, each checked however many of
    // them hold it, and the set of them by symbol and identity. Digests have no
    // order, so a record is keyed by its identity's text.
    std::vector<HeldRecord> held;
    std::set<std::pair<std::string, std::string>> holds;
    for (std::size_t index = 0; index < interfaces.size(); ++index) {
        for (const artifact::Entry& entry : interfaces[index].entries) {
            held.push_back(HeldRecord{&entry, described[index], origins[index]});
            holds.emplace(entry.symbol, artifact::identify(entry).to_hex());
        }
    }

    // Each record is defined, by its symbol, by the input it is bound to, and
    // by no other input of the link, which could be bound to in its place
    // (SPEC.md BIND-005, BIND-006).
    for (const HeldRecord& record : held) {
        const LinkInput& bound = (*inputs)[record.input];
        const std::string name =
            "the record of '" + artifact::displayed(record.entry->name) + "' in '" + record.origin + "'";
        const auto defined = bound.symbols.find(record.entry->linkage);
        if (defined == bound.symbols.end()) {
            failures.push_back(name + " is bound to the symbol '" + artifact::displayed(record.entry->linkage) +
                               "', which '" + bound.argument + "' does not define");
            continue;
        }
        if (defined->second != Definition::Strong) {
            failures.push_back(name + " is bound to the symbol '" + artifact::displayed(record.entry->linkage) +
                               "', which '" + bound.argument + "' defines only as a definition another may replace");
            continue;
        }
        bool alone = true;
        for (std::size_t other = 0; other < inputs->size(); ++other) {
            if (other != record.input && (*inputs)[other].symbols.contains(record.entry->linkage)) {
                alone = false;
                failures.push_back(name + " is bound to the symbol '" + artifact::displayed(record.entry->linkage) +
                                   "' of '" + bound.argument + "', and '" + (*inputs)[other].argument +
                                   "' defines it too, so the link may bind it there");
            }
        }
        if (alone) {
            binding.records.push_back(BoundRecord{record.entry->name, record.entry->symbol, record.entry->linkage,
                                                  artifact::identify(*record.entry), bound.argument, bound.digest,
                                                  bound.kind == NativeKind::SharedLibrary});
        }
    }

    // Each record a claim of a linked unit rests on is held by an interface
    // of this link (SPEC.md BIND-004).
    std::set<std::pair<std::string, std::string>> relied;
    for (std::size_t index = 0; index < interfaces.size(); ++index) {
        for (const artifact::Dependency& record : interfaces[index].relies) {
            if (!relied.emplace(record.symbol, record.entry.to_hex()).second) {
                continue;
            }
            if (!holds.contains({record.symbol, record.entry.to_hex()})) {
                failures.push_back("the claims of '" + origins[index] + "' rest on the record of '" +
                                   artifact::displayed(record.symbol) + "', entry " + short_digest(record.entry) +
                                   ", and no interface this link imports binds that record to an input it links");
                continue;
            }
            ++binding.relied;
        }
    }
    if (!failures.empty()) {
        return std::unexpected(std::move(failures));
    }
    return binding;
}

void print_link_binding(const LinkBinding& binding, std::ostream& out) {
    out << "C++L link binding report\n";
    out << "=========================\n\n";
    out << "Interfaces bound to inputs:  " << binding.interfaces << "\n";
    out << "Records bound:               " << binding.records.size() << "\n";
    for (const BoundRecord& record : binding.records) {
        out << "  bound:                     contract of " << artifact::displayed(record.name) << " ["
            << artifact::displayed(record.symbol) << "], entry " << short_digest(record.identity) << ", to '"
            << record.input << "' (" << short_digest(record.digest) << "), which defines '"
            << artifact::displayed(record.linkage) << "'\n";
    }
    out << "Records relied on:           " << binding.relied
        << " that the claims of the units with interfaces here rest on, each bound above\n";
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
}

} // namespace cppl::driver::detail
