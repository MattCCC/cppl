#include "resource_link.hpp"

#include "cppl/artifact/certificate.hpp"
#include "cppl/json/json.hpp"
#include "cppl/resource/certificate.hpp"
#include "cppl/resource/program.hpp"
#include "cppl/resource/state.hpp"
#include "cppl/source/digest.hpp"
#include "decode.hpp"
#include "wire.hpp"

#include <algorithm>
#include <map>
#include <set>
#include <span>
#include <string>
#include <string_view>
#include <utility>
#include <variant>

namespace cppl::interchange {
namespace {
using detail::field;
using detail::require;
using json::Array;
using json::Object;
using json::Value;
using Units = std::map<std::string, ResourceUnit>;

Value state(const resource::ResourceState& value) {
    return Object{
        {"chunks", std::to_string(value.chunks.size())},   {"releaseTokens", std::to_string(value.releases.size())},
        {"guarded", std::to_string(value.guarded.size())}, {"provenance", std::to_string(value.provenance.size())},
        {"extents", std::to_string(value.extents.size())}, {"null", std::to_string(value.null.size())}};
}

// The canonical certificate writer carries all terms, permissions, generations,
// versions and exceptional outcomes. Counts are for display only.
Value effects(const resource::Summary& contract) {
    return Object{{"symbol", contract.symbol},
                  {"implementation", contract.implementation},
                  {"pointerParameters", std::to_string(contract.pointer_parameters)},
                  {"pointerResults", std::to_string(contract.pointer_results)},
                  {"live", std::to_string(contract.live.size())},
                  {"regions", std::to_string(contract.regions)},
                  {"freshRegions", std::to_string(contract.fresh_regions)},
                  {"pre", state(contract.pre)},
                  {"normal", state(contract.normal.state)},
                  {"exceptional", contract.exceptional ? state(contract.exceptional->state) : Value{}}};
}

Units replay(const Value& request, std::span<const ResourceInput> inputs) {
    detail::fields(request, {"format", "verifier", "configuration", "root", "providers"});
    require(field(request, "format").as_string() == "cppl-vir-resource-link-1" &&
                field(request, "verifier").as_string() == verifier_digest(),
            "incompatible resource link profile");
    const auto& configuration = field(request, "configuration").as_string();
    const auto& providers = field(request, "providers").as_array();
    require(!configuration.empty() && !providers.empty() && providers.size() <= dependency_limit &&
                inputs.size() == providers.size() + 1,
            "wrong resource provider count");
    std::set<std::string> pending{field(request, "root").as_string()};
    for (const auto& pin : providers)
        require(pending.insert(pin.as_string()).second, "duplicate resource pin");
    Units units;
    for (const auto& input : inputs) {
        const auto pin = source::hash_bytes(input.certificate).to_hex();
        require(pending.erase(pin) == 1, "unexpected resource certificate digest");
        auto unit = replay_resources(input.certificate, input.evidence);
        require(unit.certificate.binding.configuration == configuration, "resource configuration mismatch");
        // Definition numbers in summaries are meaningful only in their original context.
        require(units.empty() || units.begin()->second.definitions == unit.definitions,
                "resource definition context mismatch");
        units.emplace(pin, std::move(unit));
    }
    return units;
}

struct Definition {
    std::string pin;
    const resource::Summary* summary;
};

struct Graph {
    std::map<std::string, Definition> definitions;
    std::map<std::string, std::set<std::string>> edges;
    std::set<std::string> active;
    std::set<std::string> visited;
    Array links;

    void visit(const std::string& pin) {
        if (visited.contains(pin))
            return;
        require(active.insert(pin).second, "cyclic resource imports");
        for (const auto& child : edges.at(pin))
            visit(child);
        active.erase(pin);
        visited.insert(pin);
    }

    void connect(const std::string& pin, const resource::Certificate& certificate) {
        auto& dependencies = edges[pin];
        std::set<std::string> calls;
        for (const auto& body : certificate.functions) {
            for (const auto& node : body.program.nodes) {
                if (const auto* call = std::get_if<resource::Call>(&node.operation)) {
                    require(call->callee < body.program.callees.size(), "invalid resource call");
                    calls.insert(body.program.callees.at(call->callee).symbol);
                }
            }
        }
        for (const auto& imported : certificate.imports) {
            const auto match = definitions.find(imported.symbol);
            if (imported.origin == resource::SummaryOrigin::Asserted) {
                require(match == definitions.end(), "asserted resource summary shadows definition");
                continue;
            }
            require(imported.origin == resource::SummaryOrigin::Imported && match != definitions.end() &&
                        match->second.pin != pin && calls.contains(imported.symbol),
                    "missing or unused resource provider");
            auto expected = imported;
            expected.origin = resource::SummaryOrigin::Checked;
            require(expected == *match->second.summary, "resource implementation or effect mismatch");
            dependencies.insert(match->second.pin);
            links.emplace_back(
                Object{{"consumer", pin}, {"provider", match->second.pin}, {"effects", effects(imported)}});
        }
    }
};
} // namespace

Output resource_exports(std::string_view bytes, std::string_view evidence) {
    const auto unit = replay_resources(bytes, evidence);
    resource::Certificate exported;
    exported.binding = unit.certificate.binding;
    Array summaries;
    for (const auto& function : unit.certificate.functions) {
        auto& entry = exported.imports.emplace_back(function.program.contract);
        require(entry.origin == resource::SummaryOrigin::Checked, "expected checked resource body");
        entry.origin = resource::SummaryOrigin::Imported;
        summaries.emplace_back(effects(entry));
    }
    const auto text = artifact::write_certificate(exported);
    require(std::ranges::all_of(text, [](char c) { return c == '\n' || (c >= ' ' && c <= '~'); }),
            "non-printable resource export");
    const Value report =
        Object{{"format", "cppl-vir-resource-exports-1"}, {"verifier", verifier_digest()},   {"unit", unit.report},
               {"definitions", unit.definitions},         {"effects", std::move(summaries)}, {"imports", text}};
    return {true, report.dump()};
}

// A common logical context and exact inventory permit joint transport.
// Neither checker establishes a simulation between these two programs.
Output verify_unit(const Value& input) {
    detail::fields(input, {"format", "bundle", "certificate", "configuration"});
    require(field(input, "format").as_string() == "cppl-vir-unit-1", "unknown unit version");
    const auto& archive = field(input, "bundle");
    const auto& digest = field(archive, "digest").as_string();
    const auto proof = replay_bundle(archive, digest, false);
    if (!proof.success)
        return proof;
    const auto logical = json::parse(proof.text);
    const auto& configuration = field(input, "configuration").as_string();
    const auto& certificate = field(input, "certificate").as_string();
    const auto& evidence = field(archive, "evidence").as_string();
    auto exports = resource_exports(certificate, evidence);
    if (!exports.success)
        return exports;
    const auto resources = json::parse(exports.text);
    const auto& unit = field(resources, "unit");
    require(!configuration.empty() && field(unit, "configuration").as_string() == configuration,
            "unit configuration mismatch");
    const auto& document = field(archive, "document");
    const auto prefix = field(document, "module").as_string() + "/";
    const auto implementation = "sha256:" + field(logical, "virDigest").as_string();
    std::set<std::string> uncovered;
    for (const auto& entry : field(document, "declarations").as_array())
        if (field(entry, "kind").as_string() == "function")
            uncovered.insert(prefix + field(entry, "name").as_string());
    for (const auto& summary : field(unit, "functions").as_array())
        require(field(summary, "implementation").as_string() == implementation &&
                    uncovered.erase(field(summary, "symbol").as_string()) == 1,
                "unit symbol or implementation mismatch");
    require(uncovered.empty(), "missing resource function");
    const Value report = Object{{"format", "cppl-vir-unit-result-1"},
                                {"success", true},
                                {"scope", "two-submitted-models"},
                                {"sourceCorrespondence", "UNVERIFIED"},
                                {"executionCorrespondence", "UNVERIFIED"},
                                {"digest", fingerprint(input)},
                                {"bundle", digest},
                                {"logical", logical},
                                {"resources", resources}};
    return {true, report.dump()};
}

Output link_resources(const Value& request, std::span<const ResourceInput> inputs) {
    const auto units = replay(request, inputs);
    const auto& root = field(request, "root").as_string();
    Graph graph;
    Array reports;
    bool conditional = false;
    for (const auto& [pin, unit] : units) {
        for (const auto& function : unit.certificate.functions) {
            const auto& summary = function.program.contract;
            require(summary.origin == resource::SummaryOrigin::Checked &&
                        graph.definitions.emplace(summary.symbol, Definition{pin, &summary}).second,
                    "ambiguous resource implementation");
        }
        reports.push_back(unit.report);
        conditional = conditional || field(unit.report, "assurance").as_string() == "CONDITIONAL";
    }
    for (const auto& [pin, unit] : units)
        graph.connect(pin, unit.certificate);
    graph.visit(root);
    require(graph.visited.size() == units.size(), "unreachable resource provider");
    // MEM-022 forbids upgrading the original verdict even after a successful link.
    const Value result = Object{{"format", "cppl-vir-resource-graph-1"},
                                {"success", true},
                                {"scope", "submitted-certificates-only"},
                                {"sourceCorrespondence", "UNVERIFIED"},
                                {"verifier", verifier_digest()},
                                {"root", root},
                                {"assurance", conditional ? "CONDITIONAL" : "CHECKED"},
                                {"definitions", units.at(root).definitions},
                                {"units", std::move(reports)},
                                {"links", std::move(graph.links)}};
    return {true, result.dump()};
}
} // namespace cppl::interchange
