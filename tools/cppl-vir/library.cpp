#include "cppl/json/json.hpp"
#include "decode.hpp"
#include "wire.hpp"

#include <algorithm>
#include <optional>
#include <ranges>
#include <set>
#include <span>
#include <string>
#include <utility>
#include <vector>

namespace cppl::interchange {
namespace {
using detail::field;
using detail::require;
using json::Array;
using json::Object;
using json::Value;
using Names = std::set<std::string>;

void calls(const Value& term, Names& references) {
    if (term.is_array()) {
        const auto& operands = term.as_array();
        if (operands.size() == 3 && operands[0].is_string() && operands[0].as_string() == "call" &&
            operands[1].is_string() && operands[2].is_array())
            references.insert(operands[1].as_string());
        for (const auto& operand : operands)
            calls(operand, references);
    } else if (term.is_object()) {
        for (const auto& member : term.as_object())
            calls(member.second, references);
    }
}

Names references_of(const Value& entry) {
    Names references;
    calls(entry, references);
    if (const auto* by = entry.find("by"); by && !by->is_null()) {
        references.insert(by->is_string() ? by->as_string() : field(*by, "law").as_string());
        if (const auto* premise = by->find("premise"))
            references.insert(premise->as_string());
    }
    return references;
}
} // namespace

// Projection only chooses a document. The decoder and verifier must accept
// the entire resulting document before any exported proof is available.
Output select_exports(const Submission& unit, std::span<const std::string> packages,
                      std::span<const std::string> selected) {
    auto verified = verify(unit, Mode::Verify, std::nullopt);
    if (!verified.success)
        return verified;
    const auto& entries = field(unit.document, "declarations").as_array();
    Names needed(selected.begin(), selected.end());
    require(!needed.empty() && needed.size() == selected.size(), "empty or duplicate export selection");
    Names providers;
    Array declarations;
    // Calls and proof references can only target earlier declarations.
    for (const auto& current : entries | std::views::reverse) {
        if (!needed.erase(field(current, "name").as_string()))
            continue;
        declarations.push_back(current);
        for (const auto& name : references_of(current)) {
            const auto sep = name.find('/');
            if (sep == std::string::npos)
                needed.insert(name);
            else
                providers.insert(name.substr(0, sep));
        }
    }
    require(needed.empty(), "unknown export selection");
    std::ranges::reverse(declarations);
    Object pins;
    for (const auto& pin : field(unit.document, "imports").as_object())
        if (providers.contains(pin.first))
            pins.push_back(pin);
    Object payload;
    for (const auto& item : unit.document.as_object())
        if (item.first != "declarations" && item.first != "imports")
            payload.push_back(item);
    payload.emplace_back("imports", std::move(pins));
    payload.emplace_back("declarations", std::move(declarations));
    const auto include = [&](const auto& self, const std::string& name) -> void {
        for (const auto& edge : field(unit.dependencies.at(name).document, "imports").as_object())
            if (providers.insert(edge.first).second)
                self(self, edge.first);
    };
    for (const auto& name : providers)
        include(include, name);
    std::vector<std::string> subset;
    for (const auto& text : packages) {
        const auto package = detail::parse(text, package_limit);
        if (providers.contains(field(field(package, "document"), "module").as_string()))
            subset.push_back(text);
    }
    auto projected = decode(Value(std::move(payload)).dump(), subset);
    if (!projected)
        return refusal(projected.error());
    return verify(*projected, Mode::Pack, std::nullopt);
}

Output dependency_graph(const Submission& unit) {
    auto verified = verify(unit, Mode::Verify, std::nullopt);
    if (!verified.success)
        return verified;
    Array nodes;
    const auto append = [&](const Value& document, const Value& pin) {
        const auto& name = field(document, "module").as_string();
        const auto prefix = name + "/";
        Array declarations;
        for (const auto& entry : field(document, "declarations").as_array()) {
            Array uses;
            for (const auto& reference : references_of(entry))
                uses.emplace_back(reference.contains('/') ? reference : prefix + reference);
            declarations.emplace_back(Object{{"name", prefix + field(entry, "name").as_string()},
                                             {"kind", field(entry, "kind")},
                                             {"at", field(entry, "at")},
                                             {"references", std::move(uses)}});
        }
        nodes.emplace_back(Object{{"module", name},
                                  {"frontend", field(document, "frontend")},
                                  {"moduleDigest", fingerprint(document)},
                                  {"packageDigest", pin},
                                  {"imports", field(document, "imports")},
                                  {"declarations", std::move(declarations)}});
    };
    for (const auto& item : unit.dependencies)
        append(item.second.document, item.second.digest);
    append(unit.document, Value{});
    const Value report = Object{{"format", "cppl-vir-graph-1"},
                                {"root", field(unit.document, "module")},
                                {"modules", std::move(nodes)},
                                {"verification", json::parse(verified.text)}};
    return {true, report.dump()};
}
} // namespace cppl::interchange
