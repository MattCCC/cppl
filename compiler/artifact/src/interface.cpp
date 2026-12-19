#include "cppl/artifact/interface.hpp"

#include "cppl/source/digest.hpp"
#include "interface_binding.hpp"
#include "interface_laws.hpp"
#include "interface_profile.hpp"
#include "interface_text.hpp"

#include <algorithm>
#include <array>
#include <cstddef>
#include <cstdint>
#include <expected>
#include <optional>
#include <string>
#include <string_view>
#include <utility>
#include <vector>

namespace cppl::artifact {
namespace {

using detail::digest_field;
using detail::encode;
using detail::in_order;
using detail::kUpperHex;
using detail::Line;
using detail::malformed;
using detail::number_field;
using detail::parse_digest;
using detail::Parser;
using detail::quoted;
using detail::single_text;
using detail::text_field;

std::string_view describe(Correctness correctness) {
    return correctness == Correctness::Total ? "total" : "partial";
}

std::string premise_line(const Premise& premise) {
    return "premise " + premise.identity.to_hex() + " " + std::to_string(premise.line) + " " + encode(premise.file) +
           " " + encode(premise.name);
}

std::string model_line(const Model& model) {
    return "model " + model.identity.to_hex() + " " + encode(model.name);
}

std::string unsafe_line(const UnsafeBlock& block) {
    return "unsafe " + std::to_string(block.line) + " " + std::to_string(block.column) + " " + encode(block.file);
}

std::string runtime_location(const RuntimeCheck& check) {
    return "runtime " + std::to_string(check.line) + " " + std::to_string(check.column) + " " + encode(check.file) +
           " " + encode(check.refinement);
}

std::string runtime_origin(const RuntimeCheck& check) {
    return encode(check.owner) + " " + std::to_string(check.offset);
}

std::string runtime_line(const RuntimeCheck& check) {
    return runtime_location(check) + " " + encode(check.predicate) + " " + runtime_origin(check);
}

// What identifies a runtime validation site: where it is and what it enters,
// never how the predicate was shown.
std::string runtime_identity(const RuntimeCheck& check) {
    return runtime_location(check) + " " + runtime_origin(check);
}

std::string dependency_line(const Dependency& dependency) {
    return "depends " + dependency.entry.to_hex() + " " + encode(dependency.symbol);
}

// A repeated item's lines in canonical order, each once.
template <typename Item, typename Render>
std::vector<std::string> canonical_lines(const std::vector<Item>& items, Render render) {
    std::vector<std::string> lines;
    lines.reserve(items.size());
    for (const Item& item : items) {
        lines.push_back(render(item));
    }
    std::ranges::sort(lines);
    const auto duplicates = std::ranges::unique(lines);
    lines.erase(duplicates.begin(), duplicates.end());
    return lines;
}

// One entry's lines, `entry` through `end`, each ending in a newline.
std::string entry_text(const Entry& entry) {
    std::string text;
    const auto line = [&text](std::string_view content) {
        text += content;
        text += '\n';
    };
    line("entry " + encode(entry.symbol));
    line("name " + encode(entry.name));
    line("statement " + entry.statement.to_hex());
    line("contract " + encode(entry.contract));
    line("status proven");
    line("correctness " + std::string(describe(entry.correctness)));
    line("linkage " + encode(entry.linkage));
    line("object " + entry.object.to_hex());
    if (!entry.exported) {
        line("unexported");
    }
    for (const std::string& premise : canonical_lines(entry.premises, premise_line)) {
        line(premise);
    }
    for (const std::string& model : canonical_lines(entry.models, model_line)) {
        line(model);
    }
    for (const std::string& block : canonical_lines(entry.unsafe, unsafe_line)) {
        line(block);
    }
    for (const std::string& check : canonical_lines(entry.runtime, runtime_line)) {
        line(check);
    }
    for (const std::string& dependency : canonical_lines(entry.depends, dependency_line)) {
        line(dependency);
    }
    line("end");
    return text;
}

// Why an entry could not be read back as written, if it could not.
std::optional<std::string> entry_problem(const Entry& entry) {
    if (entry.symbol.empty() || entry.name.empty() || entry.contract.empty() || entry.linkage.empty()) {
        return "an entry lacks its symbol, name, contract or native symbol";
    }
    for (const Premise& premise : entry.premises) {
        if (premise.name.empty() || premise.file.empty() || premise.line == 0) {
            return "a premise of '" + entry.name + "' lacks its name or location";
        }
    }
    for (const Model& model : entry.models) {
        if (model.name.empty()) {
            return "a model '" + entry.name + "' rests on lacks its name";
        }
    }
    for (const UnsafeBlock& block : entry.unsafe) {
        if (block.file.empty() || block.line == 0) {
            return "an unsafe block of '" + entry.name + "' lacks its location";
        }
    }
    for (const RuntimeCheck& check : entry.runtime) {
        if (check.file.empty() || check.line == 0 || check.refinement.empty() || check.predicate.empty()) {
            return "a runtime validation site of '" + entry.name + "' lacks its location, refinement or predicate";
        }
        if (check.owner.empty() || check.offset == 0 || !std::in_range<std::uint32_t>(check.offset)) {
            return "a runtime validation site of '" + entry.name + "' lacks a valid owner or probe offset";
        }
    }
    for (const Dependency& dependency : entry.depends) {
        if (dependency.symbol.empty()) {
            return "a dependency of '" + entry.name + "' lacks its symbol";
        }
    }
    if (entry.premises.size() > kMaxEntryItems || entry.models.size() > kMaxEntryItems ||
        entry.unsafe.size() > kMaxEntryItems || entry.runtime.size() > kMaxEntryItems ||
        entry.depends.size() > kMaxEntryItems) {
        return "'" + entry.name + "' rests on more than " + std::to_string(kMaxEntryItems) + " items of one kind";
    }
    return std::nullopt;
}

// One entry's fields after its opening line, in the order the format fixes.
std::expected<Entry, ParseError> parse_entry(Parser& parser, const Line& opening) {
    Entry entry;
    auto symbol = text_field(opening, 1);
    if (!symbol) {
        return std::unexpected(symbol.error());
    }
    entry.symbol = std::move(*symbol);

    auto name_line = parser.take("name", 1);
    if (!name_line) {
        return std::unexpected(name_line.error());
    }
    auto name = text_field(*name_line, 1);
    if (!name) {
        return std::unexpected(name.error());
    }
    entry.name = std::move(*name);

    auto statement_line = parser.take("statement", 1);
    if (!statement_line) {
        return std::unexpected(statement_line.error());
    }
    auto statement = digest_field(*statement_line, 1);
    if (!statement) {
        return std::unexpected(statement.error());
    }
    entry.statement = *statement;

    auto contract_line = parser.take("contract", 1);
    if (!contract_line) {
        return std::unexpected(contract_line.error());
    }
    auto contract = text_field(*contract_line, 1);
    if (!contract) {
        return std::unexpected(contract.error());
    }
    entry.contract = std::move(*contract);

    // Only a contract every obligation of which the kernel accepted is ever
    // recorded, so any other status is refused rather than read as one
    // (SPEC.md TUBOUND-002).
    auto status = parser.take("status", 1);
    if (!status) {
        return std::unexpected(status.error());
    }
    if (status->fields[1] != "proven") {
        return malformed("the entry for " + quoted(entry.name) + " records status " + quoted(status->fields[1]) +
                             "; only a proven contract is recorded",
                         *status);
    }

    auto correctness = parser.take("correctness", 1);
    if (!correctness) {
        return std::unexpected(correctness.error());
    }
    if (correctness->fields[1] == "total") {
        entry.correctness = Correctness::Total;
    } else if (correctness->fields[1] == "partial") {
        entry.correctness = Correctness::Partial;
    } else {
        return malformed("'correctness' is neither 'total' nor 'partial'", *correctness);
    }

    // The implementation the record is bound to: the native symbol defining
    // the function, and the object defining it (SPEC.md BIND-001).
    auto linkage_line = parser.take("linkage", 1);
    if (!linkage_line) {
        return std::unexpected(linkage_line.error());
    }
    auto linkage = text_field(*linkage_line, 1);
    if (!linkage) {
        return std::unexpected(linkage.error());
    }
    entry.linkage = std::move(*linkage);
    auto object_line = parser.take("object", 1);
    if (!object_line) {
        return std::unexpected(object_line.error());
    }
    auto object = digest_field(*object_line, 1);
    if (!object) {
        return std::unexpected(object.error());
    }
    entry.object = *object;
    auto unexported = parser.take_if("unexported", 0);
    if (!unexported) {
        return std::unexpected(unexported.error());
    }
    entry.exported = !unexported->has_value();

    std::string_view previous;
    while (true) {
        auto line = parser.take_if("premise", 4);
        if (!line) {
            return std::unexpected(line.error());
        }
        if (!line->has_value()) {
            break;
        }
        const Line& premise_line = **line;
        if (entry.premises.size() == kMaxEntryItems) {
            return malformed("an entry rests on more than " + std::to_string(kMaxEntryItems) + " premises",
                             premise_line);
        }
        if (auto ordered = in_order(previous, premise_line, "premises"); !ordered) {
            return std::unexpected(ordered.error());
        }
        previous = premise_line.text;
        auto identity = digest_field(premise_line, 1);
        auto at = number_field(premise_line, 2, 1);
        auto file = text_field(premise_line, 3);
        auto law = text_field(premise_line, 4);
        if (!identity || !at || !file || !law) {
            return std::unexpected(!identity ? identity.error()
                                   : !at     ? at.error()
                                   : !file   ? file.error()
                                             : law.error());
        }
        entry.premises.push_back(Premise{*identity, std::move(*law), std::move(*file), *at});
    }

    previous = {};
    while (true) {
        auto line = parser.take_if("model", 2);
        if (!line) {
            return std::unexpected(line.error());
        }
        if (!line->has_value()) {
            break;
        }
        const Line& model_line = **line;
        if (entry.models.size() == kMaxEntryItems) {
            return malformed("an entry rests on more than " + std::to_string(kMaxEntryItems) + " models", model_line);
        }
        if (auto ordered = in_order(previous, model_line, "models"); !ordered) {
            return std::unexpected(ordered.error());
        }
        previous = model_line.text;
        auto identity = digest_field(model_line, 1);
        auto modeled = text_field(model_line, 2);
        if (!identity || !modeled) {
            return std::unexpected(!identity ? identity.error() : modeled.error());
        }
        entry.models.push_back(Model{*identity, std::move(*modeled)});
    }

    previous = {};
    while (true) {
        auto line = parser.take_if("unsafe", 3);
        if (!line) {
            return std::unexpected(line.error());
        }
        if (!line->has_value()) {
            break;
        }
        const Line& block_line = **line;
        if (entry.unsafe.size() == kMaxEntryItems) {
            return malformed("an entry rests on more than " + std::to_string(kMaxEntryItems) + " unsafe blocks",
                             block_line);
        }
        if (auto ordered = in_order(previous, block_line, "unsafe blocks"); !ordered) {
            return std::unexpected(ordered.error());
        }
        previous = block_line.text;
        auto at = number_field(block_line, 1, 1);
        auto column = number_field(block_line, 2, 0);
        auto file = text_field(block_line, 3);
        if (!at || !column || !file) {
            return std::unexpected(!at ? at.error() : !column ? column.error() : file.error());
        }
        entry.unsafe.push_back(UnsafeBlock{std::move(*file), *at, *column});
    }

    previous = {};
    while (true) {
        auto line = parser.take_if("runtime", 7);
        if (!line) {
            return std::unexpected(line.error());
        }
        if (!line->has_value()) {
            break;
        }
        const Line& check_line = **line;
        if (entry.runtime.size() == kMaxEntryItems) {
            return malformed("an entry rests on more than " + std::to_string(kMaxEntryItems) +
                                 " runtime validation sites",
                             check_line);
        }
        if (auto ordered = in_order(previous, check_line, "runtime validation sites"); !ordered) {
            return std::unexpected(ordered.error());
        }
        previous = check_line.text;
        auto at = number_field(check_line, 1, 1);
        auto column = number_field(check_line, 2, 0);
        auto file = text_field(check_line, 3);
        auto refinement = text_field(check_line, 4);
        auto predicate = text_field(check_line, 5);
        if (!at || !column || !file || !refinement || !predicate) {
            return std::unexpected(!at           ? at.error()
                                   : !column     ? column.error()
                                   : !file       ? file.error()
                                   : !refinement ? refinement.error()
                                                 : predicate.error());
        }
        auto owner = text_field(check_line, 6);
        auto offset = number_field(check_line, 7, 1);
        if (!owner || !offset) {
            return std::unexpected(!owner ? owner.error() : offset.error());
        }
        entry.runtime.push_back(RuntimeCheck{std::move(*file), *at, *column, std::move(*refinement),
                                             std::move(*predicate), std::move(*owner), *offset});
    }

    previous = {};
    while (true) {
        auto line = parser.take_if("depends", 2);
        if (!line) {
            return std::unexpected(line.error());
        }
        if (!line->has_value()) {
            break;
        }
        const Line& dependency_line = **line;
        if (entry.depends.size() == kMaxEntryItems) {
            return malformed("an entry rests on more than " + std::to_string(kMaxEntryItems) + " imported contracts",
                             dependency_line);
        }
        if (auto ordered = in_order(previous, dependency_line, "dependencies"); !ordered) {
            return std::unexpected(ordered.error());
        }
        previous = dependency_line.text;
        auto identity = digest_field(dependency_line, 1);
        auto callee = text_field(dependency_line, 2);
        if (!identity || !callee) {
            return std::unexpected(!identity ? identity.error() : callee.error());
        }
        entry.depends.push_back(Dependency{std::move(*callee), *identity});
    }

    if (auto end = parser.take("end", 0); !end) {
        return std::unexpected(end.error());
    }
    return entry;
}

} // namespace

std::string displayed(std::string_view text) {
    std::string shown;
    shown.reserve(text.size());
    for (const char character : text) {
        const auto byte = static_cast<unsigned char>(character);
        if (byte >= 0x20U && byte <= 0x7EU && byte != '%') {
            shown.push_back(character);
            continue;
        }
        shown.push_back('%');
        shown.push_back(kUpperHex[static_cast<std::size_t>(byte >> 4U)]);
        shown.push_back(kUpperHex[static_cast<std::size_t>(byte & 0x0FU)]);
    }
    return shown;
}

source::Digest identify(const Entry& entry) {
    // What the record says was verified, and what that verification rests on,
    // each item once and in canonical order. The name and the contract's
    // description are for diagnostics, and a premise's or a model's name and
    // a premise's location only say where an assumption with that identity was
    // written: none of them enters (SPEC.md TUBOUND-009). The native symbol
    // enters, since a record of another symbol describes another function; the
    // object does not, since the same verified function rebuilt is bound anew
    // where it is linked (SPEC.md BIND-003, BIND-004).
    const auto unique = []<typename Item, typename Key>(const std::vector<Item>& items, Key key) {
        std::vector<std::string> keys;
        keys.reserve(items.size());
        for (const Item& item : items) {
            keys.push_back(key(item));
        }
        std::ranges::sort(keys);
        const auto repeated = std::ranges::unique(keys);
        keys.erase(repeated.begin(), repeated.end());
        return keys;
    };
    source::Hasher hasher;
    hasher.update_field("cppl-verification-interface-entry-v5");
    hasher.update_field(entry.symbol);
    hasher.update_field(entry.linkage);
    hasher.update_field(entry.statement.to_hex());
    hasher.update_field(describe(entry.correctness));
    // A runtime validation site is where it is and what it enters; the
    // predicate is shown, not identified (SPEC.md RUNTIMECHECK-015).
    for (const auto& [kind, keys] : std::array<std::pair<std::string_view, std::vector<std::string>>, 5>{
             {{"premises", unique(entry.premises, [](const Premise& item) { return item.identity.to_hex(); })},
              {"models", unique(entry.models, [](const Model& item) { return item.identity.to_hex(); })},
              {"unsafe", unique(entry.unsafe, unsafe_line)},
              {"runtime", unique(entry.runtime, runtime_identity)},
              {"depends", unique(entry.depends, dependency_line)}}}) {
        hasher.update_field(kind);
        hasher.update_u64(keys.size());
        for (const std::string& key : keys) {
            hasher.update_field(key);
        }
    }
    return hasher.finish();
}

std::expected<std::string, std::string> serialize(const Interface& recorded) {
    const Configuration& configuration = recorded.configuration;
    if (configuration.compiler.empty() || configuration.semantics.empty() || configuration.kernel.empty() ||
        configuration.core.empty() || configuration.clang.empty() || configuration.language.empty() ||
        configuration.target.empty() || recorded.unit.empty()) {
        return std::unexpected("a configuration field or the unit is empty");
    }
    if (configuration.flags.size() > kMaxFlags) {
        return std::unexpected("more than " + std::to_string(kMaxFlags) + " options change C++ meaning");
    }

    std::vector<SourceFile> sources = recorded.sources;
    std::ranges::sort(sources, {}, [](const SourceFile& file) { return encode(file.path); });
    for (std::size_t index = 0; index < sources.size(); ++index) {
        if (sources[index].path.empty()) {
            return std::unexpected("a source file has no path");
        }
        if (index > 0 && sources[index].path == sources[index - 1].path &&
            !(sources[index].digest == sources[index - 1].digest)) {
            return std::unexpected("source '" + sources[index].path + "' is recorded with two contents");
        }
    }
    const auto repeated = std::ranges::unique(sources);
    sources.erase(repeated.begin(), repeated.end());
    if (sources.size() > kMaxSources) {
        return std::unexpected("more than " + std::to_string(kMaxSources) + " source files");
    }

    std::vector<Entry> entries = recorded.entries;
    std::ranges::sort(entries, {}, [](const Entry& entry) { return encode(entry.symbol); });
    for (std::size_t index = 0; index < entries.size(); ++index) {
        if (const std::optional<std::string> problem = entry_problem(entries[index])) {
            return std::unexpected(*problem);
        }
        if (index > 0 && entries[index].symbol == entries[index - 1].symbol) {
            return std::unexpected("'" + entries[index].name + "' is recorded twice");
        }
    }
    if (entries.size() > kMaxEntries) {
        return std::unexpected("more than " + std::to_string(kMaxEntries) + " contracts");
    }
    const std::expected<std::string, std::string> binding = detail::binding_text(recorded);
    if (!binding) {
        return std::unexpected(binding.error());
    }
    const std::expected<std::string, std::string> safety = detail::safety_text(recorded);
    if (!safety) {
        return std::unexpected(safety.error());
    }
    if (const std::optional<std::string> unbound = detail::unbound_entry(recorded)) {
        return std::unexpected(*unbound);
    }
    const std::expected<std::string, std::string> laws = detail::laws_text(recorded);
    if (!laws) {
        return std::unexpected(laws.error());
    }

    std::string text;
    const auto line = [&text](std::string_view content) {
        text += content;
        text += '\n';
    };
    line(std::string(kMagic) + " " + std::to_string(kFormatVersion));
    line("compiler " + encode(configuration.compiler));
    line("build " + configuration.build.to_hex());
    line("semantics " + encode(configuration.semantics));
    line("verifier " + configuration.verifier.to_hex());
    line("kernel " + encode(configuration.kernel));
    line("core " + encode(configuration.core));
    line("clang " + encode(configuration.clang));
    line("language " + encode(configuration.language));
    line("target " + encode(configuration.target));
    for (const std::string& flag : configuration.flags) {
        if (flag.empty()) {
            return std::unexpected("an option is empty");
        }
        line("flag " + encode(flag));
    }
    line("unit " + encode(recorded.unit));
    text += *binding;
    text += *safety;
    for (const SourceFile& file : sources) {
        line("source " + file.digest.to_hex() + " " + encode(file.path));
    }
    for (const Entry& entry : entries) {
        text += entry_text(entry);
    }
    text += *laws;

    // Every line must be one a reader accepts.
    std::size_t start = 0;
    while (start < text.size()) {
        const std::size_t end = text.find('\n', start);
        if (end - start > kMaxLineBytes) {
            return std::unexpected("a recorded line is longer than " + std::to_string(kMaxLineBytes) + " bytes");
        }
        start = end + 1;
    }

    const source::Digest checksum = source::hash_bytes(text);
    line("checksum " + checksum.to_hex());
    if (text.size() > kMaxBytes) {
        return std::unexpected("the interface would be larger than " + std::to_string(kMaxBytes) + " bytes");
    }
    return text;
}

std::expected<Interface, ParseError> parse(std::string_view text) {
    if (text.size() > kMaxBytes) {
        return std::unexpected(
            ParseError{"it is larger than the " + std::to_string(kMaxBytes) + " bytes an interface may have", 0});
    }

    // The format and its version come first, so an artifact of another format
    // or version is named as that rather than as a corrupt one of this.
    const std::size_t first_end = text.find('\n');
    const std::string_view first = text.substr(0, std::min(first_end, kMaxLineBytes));
    const std::string expected_first = std::string(kMagic) + " " + std::to_string(kFormatVersion);
    if (first != expected_first) {
        const std::string prefix = std::string(kMagic) + " ";
        if (first.starts_with(prefix)) {
            return std::unexpected(ParseError{"it is format version " + quoted(first.substr(prefix.size())) +
                                                  ", and this compiler reads only version " +
                                                  std::to_string(kFormatVersion),
                                              1});
        }
        return std::unexpected(ParseError{"it is not a C++L verification interface", 1});
    }
    if (first_end == std::string_view::npos || text.back() != '\n') {
        return std::unexpected(ParseError{"it is truncated: its last line is incomplete", 0});
    }

    // The checksum is the last line and covers every byte before it.
    const std::size_t before_last = text.rfind('\n', text.size() - 2);
    const std::size_t last_start = before_last == std::string_view::npos ? 0 : before_last + 1;
    if (last_start <= first_end) {
        return std::unexpected(ParseError{"it is truncated: it does not end with its checksum", 0});
    }
    const std::string_view last = text.substr(last_start, text.size() - 1 - last_start);
    constexpr std::string_view kChecksum = "checksum ";
    if (!last.starts_with(kChecksum)) {
        return std::unexpected(ParseError{"it is truncated: it does not end with its checksum", 0});
    }
    const std::optional<source::Digest> recorded_checksum = parse_digest(last.substr(kChecksum.size()));
    if (!recorded_checksum.has_value()) {
        return std::unexpected(ParseError{"its checksum line is malformed", 0});
    }
    if (!(source::hash_bytes(text.substr(0, last_start)) == *recorded_checksum)) {
        return std::unexpected(ParseError{"it is corrupt: its checksum does not match its content", 0});
    }

    Parser parser(text.substr(first_end + 1, last_start - first_end - 1), 2);
    Interface recorded;
    Configuration& configuration = recorded.configuration;

    auto compiler = single_text(parser, "compiler");
    if (!compiler) {
        return std::unexpected(compiler.error());
    }
    configuration.compiler = std::move(*compiler);
    auto build_line = parser.take("build", 1);
    if (!build_line) {
        return std::unexpected(build_line.error());
    }
    auto build = digest_field(*build_line, 1);
    if (!build) {
        return std::unexpected(build.error());
    }
    configuration.build = *build;
    auto semantics = single_text(parser, "semantics");
    if (!semantics) {
        return std::unexpected(semantics.error());
    }
    configuration.semantics = std::move(*semantics);
    auto verifier_line = parser.take("verifier", 1);
    if (!verifier_line) {
        return std::unexpected(verifier_line.error());
    }
    auto verifier = digest_field(*verifier_line, 1);
    if (!verifier) {
        return std::unexpected(verifier.error());
    }
    configuration.verifier = *verifier;
    for (auto [key, field] :
         std::array<std::pair<std::string_view, std::string*>, 5>{{{"kernel", &configuration.kernel},
                                                                   {"core", &configuration.core},
                                                                   {"clang", &configuration.clang},
                                                                   {"language", &configuration.language},
                                                                   {"target", &configuration.target}}}) {
        auto value = single_text(parser, key);
        if (!value) {
            return std::unexpected(value.error());
        }
        *field = std::move(*value);
    }
    while (true) {
        auto line = parser.take_if("flag", 1);
        if (!line) {
            return std::unexpected(line.error());
        }
        if (!line->has_value()) {
            break;
        }
        if (configuration.flags.size() == kMaxFlags) {
            return malformed("more than " + std::to_string(kMaxFlags) + " options are recorded", **line);
        }
        auto flag = text_field(**line, 1);
        if (!flag) {
            return std::unexpected(flag.error());
        }
        configuration.flags.push_back(std::move(*flag));
    }

    auto unit = single_text(parser, "unit");
    if (!unit) {
        return std::unexpected(unit.error());
    }
    recorded.unit = std::move(*unit);
    if (auto binding = detail::parse_binding(parser, recorded); !binding) {
        return std::unexpected(binding.error());
    }
    if (auto safety = detail::parse_safety(parser, recorded); !safety) {
        return std::unexpected(safety.error());
    }

    std::string_view previous;
    while (true) {
        auto line = parser.take_if("source", 2);
        if (!line) {
            return std::unexpected(line.error());
        }
        if (!line->has_value()) {
            break;
        }
        const Line& source_line = **line;
        if (recorded.sources.size() == kMaxSources) {
            return malformed("more than " + std::to_string(kMaxSources) + " source files are recorded", source_line);
        }
        // Ordered by path, so no path is recorded twice.
        if (!previous.empty() && !(previous < source_line.fields[2])) {
            return malformed("source files are not in canonical order, or one is repeated", source_line);
        }
        previous = source_line.fields[2];
        auto digest = digest_field(source_line, 1);
        auto path = text_field(source_line, 2);
        if (!digest || !path) {
            return std::unexpected(!digest ? digest.error() : path.error());
        }
        recorded.sources.push_back(SourceFile{std::move(*path), *digest});
    }

    previous = {};
    while (true) {
        auto line = parser.take_if("entry", 1);
        if (!line) {
            return std::unexpected(line.error());
        }
        if (!line->has_value()) {
            break;
        }
        const Line& opening = **line;
        if (recorded.entries.size() == kMaxEntries) {
            return malformed("more than " + std::to_string(kMaxEntries) + " contracts are recorded", opening);
        }
        // Ordered by symbol, so no function is recorded twice.
        if (!previous.empty() && !(previous < opening.fields[1])) {
            return malformed("entries are not in canonical order, or one function is recorded twice", opening);
        }
        previous = opening.fields[1];
        auto entry = parse_entry(parser, opening);
        if (!entry) {
            return std::unexpected(entry.error());
        }
        recorded.entries.push_back(std::move(*entry));
    }
    if (auto laws = detail::parse_laws(parser, recorded); !laws) {
        return std::unexpected(laws.error());
    }

    if (!parser.done()) {
        auto line = parser.peek();
        if (!line) {
            return std::unexpected(line.error());
        }
        return malformed("found " + quoted(line->key()) + " where an entry or the checksum was expected", *line);
    }
    // Every record is bound to an object the interface names (SPEC.md BIND-001).
    if (const std::optional<std::string> unbound = detail::unbound_entry(recorded)) {
        return std::unexpected(ParseError{*unbound, 0});
    }
    return recorded;
}

} // namespace cppl::artifact
