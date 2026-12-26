#include "interface_binding.hpp"

#include "cppl/artifact/interface.hpp"
#include "cppl/source/digest.hpp"
#include "interface_text.hpp"

#include <algorithm>
#include <cstddef>
#include <expected>
#include <optional>
#include <string>
#include <string_view>
#include <utility>
#include <vector>

namespace cppl::artifact::detail {
namespace {

std::string file_line(std::string_view key, const BoundFile& file) {
    return std::string(key) + " " + file.digest.to_hex() + " " + encode(file.path);
}

std::string relies_line(const Dependency& record) {
    return "relies " + record.entry.to_hex() + " " + encode(record.symbol);
}

// A repeated item's lines in canonical order, each once.
template <typename Item, typename Render>
std::vector<std::string> canonical(const std::vector<Item>& items, Render render) {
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

std::expected<BoundFile, ParseError> bound_file(const Line& line) {
    auto digest = digest_field(line, 1);
    if (!digest) {
        return std::unexpected(digest.error());
    }
    auto path = text_field(line, 2);
    if (!path) {
        return std::unexpected(path.error());
    }
    return BoundFile{*digest, std::move(*path)};
}

// How many objects the interface may name: exactly the one its unit compiled
// to, or at least one a library was built from (SPEC.md BIND-001, BIND-002).
std::optional<std::string> object_count_problem(const Interface& recorded, std::size_t count) {
    if (!recorded.library.has_value() && count != 1) {
        return "a unit's interface names " + std::to_string(count) + " objects, not the one its unit compiled to";
    }
    if (recorded.library.has_value() && count == 0) {
        return "a library's interface names no object the library was built from";
    }
    if (count > kMaxObjects) {
        return "more than " + std::to_string(kMaxObjects) + " objects are named";
    }
    return std::nullopt;
}

} // namespace

std::expected<std::string, std::string> binding_text(const Interface& recorded) {
    std::string text;
    if (recorded.library.has_value()) {
        if (recorded.library->path.empty()) {
            return std::unexpected("the library has no name");
        }
        text += file_line("library", *recorded.library) + "\n";
    }
    if (std::ranges::any_of(recorded.objects, [](const BoundFile& file) { return file.path.empty(); })) {
        return std::unexpected("an object has no name");
    }
    const std::vector<std::string> objects =
        canonical(recorded.objects, [](const BoundFile& file) { return file_line("object", file); });
    if (const std::optional<std::string> problem = object_count_problem(recorded, objects.size())) {
        return std::unexpected(*problem);
    }
    for (const std::string& object : objects) {
        text += object + "\n";
    }
    if (recorded.definitions.size() > kMaxDefinitions) {
        return std::unexpected("too many definitions");
    }
    std::vector<std::string> definitions;
    for (const auto& [symbol, meaning] : recorded.definitions) {
        if (symbol.empty()) {
            return std::unexpected("a definition has no symbol");
        }
        definitions.push_back("definition " + encode(symbol) + " " + (meaning ? meaning->to_hex() : "-"));
    }
    std::ranges::sort(definitions);
    for (const std::string& definition : definitions) {
        text += definition + "\n";
    }
    if (std::ranges::any_of(recorded.relies, [](const Dependency& record) { return record.symbol.empty(); })) {
        return std::unexpected("a record relied on has no symbol");
    }
    const std::vector<std::string> relies = canonical(recorded.relies, relies_line);
    if (relies.size() > kMaxRelies) {
        return std::unexpected("more than " + std::to_string(kMaxRelies) + " records are relied on");
    }
    for (const std::string& record : relies) {
        text += record + "\n";
    }
    return text;
}

std::expected<void, ParseError> parse_binding(Parser& parser, Interface& recorded) {
    auto library = parser.take_if("library", 2);
    if (!library) {
        return std::unexpected(library.error());
    }
    if (library->has_value()) {
        auto file = bound_file(**library);
        if (!file) {
            return std::unexpected(file.error());
        }
        recorded.library = std::move(*file);
    }

    std::string_view previous;
    while (true) {
        auto line = parser.take_if("object", 2);
        if (!line) {
            return std::unexpected(line.error());
        }
        if (!line->has_value()) {
            break;
        }
        const Line& object_line = **line;
        if (recorded.objects.size() == kMaxObjects) {
            return malformed("more than " + std::to_string(kMaxObjects) + " objects are named", object_line);
        }
        if (auto ordered = in_order(previous, object_line, "objects"); !ordered) {
            return std::unexpected(ordered.error());
        }
        previous = object_line.text;
        auto file = bound_file(object_line);
        if (!file) {
            return std::unexpected(file.error());
        }
        recorded.objects.push_back(std::move(*file));
    }
    if (const std::optional<std::string> problem = object_count_problem(recorded, recorded.objects.size())) {
        return std::unexpected(ParseError{*problem, 0});
    }

    previous = {};
    while (true) {
        auto line = parser.take_if("definition", 2);
        if (!line) {
            return std::unexpected(line.error());
        }
        if (!line->has_value()) {
            break;
        }
        const Line& definition = **line;
        if (recorded.definitions.size() == kMaxDefinitions) {
            return malformed("too many definitions", definition);
        }
        if (auto ordered = in_order(previous, definition, "definitions"); !ordered) {
            return std::unexpected(ordered.error());
        }
        previous = definition.text;
        auto symbol = text_field(definition, 1);
        if (!symbol) {
            return std::unexpected(symbol.error());
        }
        std::optional<source::Digest> meaning;
        if (definition.fields[2] != "-") {
            auto digest = digest_field(definition, 2);
            if (!digest) {
                return std::unexpected(digest.error());
            }
            meaning = *digest;
        }
        if (!recorded.definitions.emplace(std::move(*symbol), meaning).second) {
            return malformed("a symbol has two definitions", definition);
        }
    }
    previous = {};
    while (true) {
        auto line = parser.take_if("relies", 2);
        if (!line) {
            return std::unexpected(line.error());
        }
        if (!line->has_value()) {
            break;
        }
        const Line& relies_line = **line;
        if (recorded.relies.size() == kMaxRelies) {
            return malformed("more than " + std::to_string(kMaxRelies) + " records are relied on", relies_line);
        }
        if (auto ordered = in_order(previous, relies_line, "records relied on"); !ordered) {
            return std::unexpected(ordered.error());
        }
        previous = relies_line.text;
        auto identity = digest_field(relies_line, 1);
        if (!identity) {
            return std::unexpected(identity.error());
        }
        auto symbol = text_field(relies_line, 2);
        if (!symbol) {
            return std::unexpected(symbol.error());
        }
        recorded.relies.push_back(Dependency{std::move(*symbol), *identity});
    }
    return {};
}

std::optional<std::string> unbound_entry(const Interface& recorded) {
    for (const Entry& entry : recorded.entries) {
        const bool named = std::ranges::any_of(recorded.objects,
                                               [&entry](const BoundFile& file) { return file.digest == entry.object; });
        if (!named) {
            return "the record of " + quoted(entry.name) + " is bound to object " + entry.object.to_short_hex(16) +
                   ", which the interface does not name";
        }
        // Only a library leaves a function it defines unexported.
        if (!entry.exported && !recorded.library.has_value()) {
            return "the record of " + quoted(entry.name) +
                   " is marked unexported, and only a library's interface marks one so";
        }
    }
    return std::nullopt;
}

} // namespace cppl::artifact::detail
