#include "library_binding.hpp"

#include "cppl/artifact/interface.hpp"
#include "cppl/driver/archive.hpp"
#include "cppl/driver/options.hpp"
#include "cppl/driver/process.hpp"
#include "cppl/driver/scratch.hpp"
#include "cppl/obligations/law_exchange.hpp"
#include "cppl/source/digest.hpp"
#include "interface_io.hpp"
#include "link_binding.hpp"
#include "native_files.hpp"
#include "pipeline_diagnostics.hpp"

#include <algorithm>
#include <cstddef>
#include <expected>
#include <filesystem>
#include <iostream>
#include <map>
#include <optional>
#include <ostream>
#include <set>
#include <string>
#include <system_error>
#include <utility>
#include <vector>

namespace cppl::driver::detail {
namespace {

std::string short_digest(const source::Digest& digest) {
    return digest.to_short_hex(16);
}

// Whether two units were verified under one configuration. The digest of the
// compiler's executable is provenance and is not compared (TRUST.md
// TCB-XTU-008).
bool same_configuration(artifact::Configuration first, artifact::Configuration second) {
    first.build = {};
    second.build = {};
    return first == second;
}

// The library the link wrote, read: its digest, and an archive's members and
// what each defines, or what a shared library exports.
struct LibraryFile {
    source::Digest digest;
    std::optional<ArchiveContent> archive;
    std::vector<SymbolTable> member_symbols;
    SymbolTable exported;
};

std::expected<LibraryFile, std::string> read_library(const LibraryOutput& output, SymbolReader& symbols) {
    const std::expected<NativeKind, std::string> kind = native_kind(output.path);
    if (!kind) {
        return std::unexpected(kind.error());
    }
    if (*kind != output.kind) {
        return std::unexpected(output.kind == NativeKind::Archive ? "it is not a static library"
                                                                  : "it is not a shared library");
    }
    LibraryFile file;
    if (output.kind == NativeKind::Archive) {
        std::expected<ArchiveContent, std::string> content = symbols.members(output.path);
        if (!content) {
            return std::unexpected(content.error());
        }
        for (const ArchiveMember& member : content->members) {
            std::expected<SymbolTable, std::string> defined = symbols.defined(member.copy, NativeKind::Object);
            if (!defined) {
                return std::unexpected("its member '" + artifact::displayed(member.name) +
                                       "' cannot be read: " + defined.error());
            }
            file.member_symbols.push_back(std::move(*defined));
        }
        file.digest = content->digest;
        file.archive = std::move(*content);
        return file;
    }
    const std::optional<source::Digest> digest = digest_of_regular_file(output.path, kMaxNativeBytes);
    if (!digest.has_value()) {
        return std::unexpected("it cannot be read whole");
    }
    std::expected<SymbolTable, std::string> exported = symbols.defined(output.path, NativeKind::SharedLibrary);
    if (!exported) {
        return std::unexpected(exported.error());
    }
    file.digest = *digest;
    file.exported = std::move(*exported);
    return file;
}

// Why an archive does not define a record's symbol once, as code, in the
// member the record is bound to (SPEC.md BIND-002).
std::optional<std::string> member_definition(const artifact::Entry& entry, const ArchiveContent& archive,
                                             const std::vector<SymbolTable>& member_symbols,
                                             const std::string& origin) {
    const std::vector<ArchiveMember>& members = archive.members;
    const std::string record = "the record of '" + artifact::displayed(entry.name) + "' in '" + origin + "'";
    const auto bound =
        std::ranges::find_if(members, [&entry](const ArchiveMember& member) { return member.digest == entry.object; });
    if (bound == members.end()) {
        return "the archive holds no member that is the object " + short_digest(entry.object) + " " + record +
               " is bound to";
    }
    const auto index = static_cast<std::size_t>(bound - members.begin());
    const auto defined = member_symbols[index].find(entry.linkage);
    if (defined == member_symbols[index].end() || defined->second != Definition::Strong) {
        return "its member '" + artifact::displayed(bound->name) + "' does not define the symbol '" +
               artifact::displayed(entry.linkage) + "' of " + record + " as code";
    }
    for (std::size_t other = 0; other < members.size(); ++other) {
        if (other != index && member_symbols[other].contains(entry.linkage)) {
            return "its members '" + artifact::displayed(bound->name) + "' and '" +
                   artifact::displayed(members[other].name) + "' both define the symbol '" +
                   artifact::displayed(entry.linkage) + "' of " + record;
        }
    }
    return std::nullopt;
}

// The units a library is built from, as their interfaces record them.
struct LibraryUnits {
    std::vector<const BoundInterface*> units;
    artifact::Configuration configuration;
    std::vector<artifact::SourceFile> sources;
};

// Every interface bound to an object of the link, each a unit of the library:
// an interface bound to a library the link links against describes that
// library, not this one. Refused when there is none, when they were produced
// under different configurations, or when two record different content for
// one source (SPEC.md BIND-002). Decided by the interfaces alone, so before
// anything is linked.
std::expected<LibraryUnits, std::string> library_units(const LinkBinding& binding) {
    LibraryUnits found;
    std::map<std::string, source::Digest> sources;
    for (const BoundInterface& unit : binding.interfaces) {
        if (binding.inputs[unit.input].kind != NativeKind::Object) {
            continue;
        }
        if (found.units.empty()) {
            found.configuration = unit.recorded.configuration;
        } else if (!same_configuration(found.units.front()->recorded.configuration, unit.recorded.configuration)) {
            return std::unexpected("verification interfaces '" + found.units.front()->origin + "' and '" + unit.origin +
                                   "' were produced under different configurations, and a library's interface "
                                   "records one");
        }
        found.units.push_back(&unit);
        for (const artifact::SourceFile& source : unit.recorded.sources) {
            const auto [known, added] = sources.try_emplace(source.path, source.digest);
            if (!added && !(known->second == source.digest)) {
                return std::unexpected("verification interface '" + unit.origin + "' records other content for '" +
                                       artifact::displayed(source.path) +
                                       "' than another unit of the library was preprocessed from");
            }
        }
    }
    if (found.units.empty()) {
        return std::unexpected("no interface this command imports is bound to an object the library is built from");
    }
    for (const auto& [path, digest] : sources) {
        found.sources.push_back(artifact::SourceFile{path, digest});
    }
    return found;
}

} // namespace

std::expected<LibraryOutput, std::string> library_written(const Options& options) {
    bool shared = false;
    bool archive = false;
    for (std::size_t index = 0; index < options.arguments.size(); ++index) {
        if (index < options.option_value.size() && options.option_value[index]) {
            continue;
        }
        const std::string& argument = options.arguments[index];
        shared = shared || argument == "-shared" || argument == "--shared" || argument == "-dynamiclib";
        archive = archive || argument == "--emit-static-lib";
    }
    if (shared && archive) {
        return std::unexpected("this command asks for both a shared and a static library");
    }
    if (!shared && !archive) {
        return std::unexpected("this command builds no library: name '--emit-static-lib' for a static library, or "
                               "'-shared' for a shared one");
    }
    if (const std::optional<std::string> problem = output_spelling_problem(options)) {
        return std::unexpected(*problem);
    }
    if (options.output.empty() || options.output == "-") {
        return std::unexpected("this command names no file for its library; name it as '-o <file>'");
    }
    std::error_code error;
    const std::filesystem::path absolute = std::filesystem::absolute(options.output, error);
    if (error) {
        return std::unexpected("the library '" + options.output + "' has no absolute path");
    }
    return LibraryOutput{absolute.lexically_normal(), archive ? NativeKind::Archive : NativeKind::SharedLibrary};
}

std::expected<LibraryInterface, std::string> bind_library(const LibraryOutput& output, const LinkBinding& binding,
                                                          SymbolReader& symbols) {
    const std::expected<LibraryFile, std::string> file = read_library(output, symbols);
    if (!file) {
        return std::unexpected("the library '" + output.path.string() +
                               "' this command built cannot be read: " + file.error());
    }
    LibraryInterface bound;
    artifact::Interface& recorded = bound.recorded;
    recorded.unit = output.path.string();
    recorded.library = artifact::BoundFile{file->digest, output.path.string()};

    // Every object, and every archive, the library was built from; a shared
    // library it links against is not part of it.
    for (const LinkedInput& input : binding.inputs) {
        if (input.kind == NativeKind::SharedLibrary) {
            continue;
        }
        std::error_code error;
        const std::filesystem::path absolute = std::filesystem::absolute(input.argument, error);
        recorded.objects.push_back(artifact::BoundFile{
            input.digest, (error ? std::filesystem::path(input.argument) : absolute).lexically_normal().string()});
    }
    if (file->archive.has_value()) {
        for (const ArchiveMember& member : file->archive->members) {
            const bool built_from = std::ranges::any_of(recorded.objects, [&member](const artifact::BoundFile& object) {
                return object.digest == member.digest;
            });
            if (!built_from) {
                return std::unexpected("the archive '" + output.path.string() + "' holds the member '" +
                                       artifact::displayed(member.name) + "' (" + short_digest(member.digest) +
                                       "), which is none of the inputs this command archived");
            }
        }
    }

    std::expected<LibraryUnits, std::string> units = library_units(binding);
    if (!units) {
        return std::unexpected(units.error());
    }
    recorded.configuration = units->configuration;
    recorded.sources = std::move(units->sources);
    bound.units = units->units.size();
    std::set<std::pair<std::string, std::string>> held;
    std::vector<artifact::Dependency> relies;
    std::vector<const artifact::Interface*> interfaces;
    for (const BoundInterface* unit : units->units) {
        relies.insert(relies.end(), unit->recorded.relies.begin(), unit->recorded.relies.end());
        interfaces.push_back(&unit->recorded);
        // validate_link has checked agreement for every repeated symbol.
        recorded.definitions.insert(unit->recorded.definitions.begin(), unit->recorded.definitions.end());
        for (const artifact::Entry& entry : unit->recorded.entries) {
            held.emplace(entry.symbol, artifact::identify(entry).to_hex());
            artifact::Entry kept = entry;
            if (file->archive.has_value()) {
                if (const std::optional<std::string> problem =
                        member_definition(entry, *file->archive, file->member_symbols, unit->origin)) {
                    return std::unexpected("the archive '" + output.path.string() + "' cannot be bound: " + *problem);
                }
            } else {
                // A function the library does not export, as code, only the
                // library's own code calls; its record is kept, marked so, for
                // the records of the library resting on it.
                const auto exported = file->exported.find(entry.linkage);
                kept.exported = exported != file->exported.end() && exported->second == Definition::Strong;
                bound.unexported += kept.exported ? 0 : 1;
            }
            recorded.entries.push_back(std::move(kept));
        }
    }
    obligations::ExportedLaws laws = obligations::joined_laws(interfaces);
    bound.omitted = laws.omitted;
    obligations::record_exported(recorded, std::move(laws));
    // What a unit of the library rests on that another unit of it records was
    // bound by this link; the rest a link of the library must bind too
    // (SPEC.md BIND-004).
    for (const artifact::Dependency& record : relies) {
        if (!held.contains({record.symbol, record.entry.to_hex()})) {
            recorded.relies.push_back(record);
        }
    }
    return bound;
}

void print_library_binding(const LibraryInterface& bound, std::ostream& out) {
    const artifact::Interface& recorded = bound.recorded;
    out << "\nC++L library binding report\n";
    out << "===========================\n\n";
    if (recorded.library.has_value()) {
        out << "Library:                     '" << artifact::displayed(recorded.library->path) << "' ("
            << short_digest(recorded.library->digest) << ")\n";
    }
    out << "Built from:                  " << recorded.objects.size() << " inputs, " << bound.units
        << " of them objects of units whose interfaces this command imports\n";
    out << "Records bound:               " << recorded.entries.size()
        << ", each to the object among them that defines it\n";
    out << "Records not exported:        " << bound.unexported
        << ", of functions the library does not export as code, which only its own code calls\n";
    out << "Records relied on outside:   " << recorded.relies.size()
        << ", which every link of the library must bind too\n";
}

int run_bound_link(const Options& options, const std::optional<LibraryOutput>& library) {
    // An interface left by an earlier build of the library must not survive
    // one that fails.
    if (library.has_value()) {
        withdraw_interface(options.emit_interface);
    }
    const ScratchDirectory scratch;
    if (scratch.path().empty()) {
        std::cerr << "cppl: error: could not create a directory to read the inputs of this link\n";
        return 1;
    }
    SymbolReader symbols(scratch.path());
    const std::optional<LinkBinding> binding = validate_or_report(options, symbols);
    if (!binding.has_value()) {
        return 1;
    }
    const std::string refusal = "cppl: error: '--cppl-emit-interface' binds the records of the units a library is "
                                "built from to the library, and ";
    const std::string note = "cppl: note: a library's interface names the library and every object it was built "
                             "from (SPEC.md BIND-002)\n";
    if (library.has_value()) {
        if (const std::expected<LibraryUnits, std::string> units = library_units(*binding); !units) {
            std::cerr << refusal << units.error() << "\n" << note;
            return 1;
        }
    }
    if (options.trust_report) {
        print_link_binding(*binding, std::cout);
    }

    const ProcessResult result = run(options.clang, options.arguments);
    if (!result.started || result.signaled) {
        std::cerr << "cppl: error: " << result.error << "\n";
        return 1;
    }
    if (result.exit_code != 0 || !library.has_value()) {
        return result.exit_code;
    }

    // A library that cannot be bound is not left behind as though the command
    // had succeeded, as a linker that fails leaves no output.
    const std::expected<LibraryInterface, std::string> bound = bind_library(*library, *binding, symbols);
    if (!bound) {
        std::cerr << refusal << bound.error() << "\n" << note;
        std::error_code ignored;
        std::filesystem::remove(library->path, ignored);
        return 1;
    }
    if (const std::expected<void, std::string> written = write_interface(options.emit_interface, bound->recorded);
        !written) {
        std::cerr << "cppl: error: cannot write verification interface '" << options.emit_interface
                  << "': " << written.error() << "\n";
        return 1;
    }
    const std::string omitted = omitted_laws(bound->omitted, "the source files of its units");
    if (!omitted.empty() && !silences_warnings(options.arguments)) {
        std::cerr << "cppl: warning: " << omitted << "\ncppl: note: " << kOmittedLawNote << "\n";
    }
    if (options.trust_report) {
        print_library_binding(*bound, std::cout);
    }
    return 0;
}

} // namespace cppl::driver::detail
