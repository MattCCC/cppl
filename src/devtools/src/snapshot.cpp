#include "cppl/devtools/snapshot.hpp"

#include "cppl/devtools/files.hpp"
#include "cppl/devtools/report.hpp"
#include "cppl/json/json.hpp"
#include "cppl/source/digest.hpp"

#include <cstddef>
#include <filesystem>
#include <map>
#include <set>
#include <string>
#include <string_view>
#include <utility>

namespace cppl::devtools {

namespace {

using json::Value;

constexpr std::string_view kFormat = "cppl-report-snapshot";
constexpr std::size_t kMaxUnits = 128;
constexpr std::size_t kMaxManifestBytes = std::size_t{64} << 10U;

bool valid_id(std::string_view id) {
    constexpr std::string_view kAlphanumeric = "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789";
    const std::string allowed = std::string(kAlphanumeric) + "_.-";
    return !id.empty() && id.size() <= 128 && kAlphanumeric.contains(id.front()) &&
           id.find_first_not_of(allowed) == std::string_view::npos;
}

std::string digest(const Value& report) {
    return source::hash_bytes(report.dump()).to_hex();
}

// The units of a manifest or a snapshot by name, in order of name.
std::map<std::string, const Value*> units_by_name(const Value& units) {
    if (!units.is_array() || units.as_array().empty() || units.as_array().size() > kMaxUnits) {
        throw Failure("expected a list of 1 to " + std::to_string(kMaxUnits) + " units");
    }
    std::map<std::string, const Value*> out;
    for (const Value& unit : units.as_array()) {
        const std::string id = unit.find_string("id").value_or("");
        if (!valid_id(id)) {
            throw Failure("a unit's id is missing or is not a plain name");
        }
        if (!out.emplace(id, &unit).second) {
            throw Failure("two units are named '" + id + "'");
        }
    }
    return out;
}

const Value& report_of(const Value& unit) {
    return *unit.find("report");
}

Value named_summary(const std::string& id, const Value& unit) {
    Value out = Value::object();
    out.set("id", id);
    out.set("sha256", *unit.find("sha256"));
    out.set("summary", summarize(report_of(unit)));
    return out;
}

bool unresolved(const Value& snapshot) {
    for (const Value& unit : snapshot.find("units")->as_array()) {
        if (report_of(unit).find("counts")->find_number("unresolved_obligations") != 0.0) {
            return true;
        }
    }
    return false;
}

} // namespace

Value capture_snapshot(const std::filesystem::path& manifest) {
    const Value document = parse_document(read_text(manifest, kMaxManifestBytes));
    Value units = Value::array();
    std::size_t total = 0;
    for (const auto& [id, unit] : units_by_name(document)) {
        const std::string path = unit->find_string("path").value_or("");
        if (path.empty() || path.contains('\0')) {
            throw Failure("unit '" + id + "' names no report path");
        }
        Value report = load_report(path);
        total += report.dump().size();
        if (total > kMaxFileBytes) {
            throw Failure("the reports are larger than one snapshot may hold");
        }
        Value entry = Value::object();
        entry.set("id", id);
        entry.set("sha256", digest(report));
        entry.set("report", std::move(report));
        units.push_back(std::move(entry));
    }
    Value snapshot = Value::object();
    snapshot.set("format", std::string(kFormat));
    snapshot.set("version", kSnapshotVersion);
    snapshot.set("units", std::move(units));
    if (snapshot.dump().size() >= kMaxFileBytes) {
        throw Failure("the reports are larger than one snapshot may hold");
    }
    return snapshot;
}

Value load_snapshot(const std::filesystem::path& path) {
    Value snapshot = parse_document(read_text(path));
    if (snapshot.find_string("format") != kFormat || snapshot.find_number("version") != kSnapshotVersion ||
        snapshot.find("units") == nullptr) {
        throw Failure("'" + path.string() + "' is not a snapshot this tool reads");
    }
    for (const auto& [id, unit] : units_by_name(*snapshot.find("units"))) {
        const Value* report = unit->find("report");
        if (report == nullptr || unit->find_string("sha256") != digest(*report)) {
            throw Failure("the report of unit '" + id + "' is not the one the snapshot was written with");
        }
        check_report(*report);
    }
    return snapshot;
}

Value summarize_snapshot(const Value& snapshot) {
    Value units = Value::array();
    for (const auto& [id, unit] : units_by_name(*snapshot.find("units"))) {
        units.push_back(named_summary(id, *unit));
    }
    Value out = Value::object();
    out.set("units", std::move(units));
    out.set("scope", "the reports given, not whole-program coverage, freshness or link closure");
    return out;
}

SnapshotComparison compare_snapshots(const Value& before, const Value& after) {
    const auto left = units_by_name(*before.find("units"));
    const auto right = units_by_name(*after.find("units"));
    std::set<std::string> names;
    for (const auto* side : {&left, &right}) {
        for (const auto& [id, unit] : *side) {
            names.insert(id);
        }
    }

    SnapshotComparison result;
    Value removed = Value::array();
    Value added = Value::array();
    Value changed = Value::array();
    Value rebuilt = Value::array();
    Value unchanged = Value::array();
    for (const std::string& id : names) {
        const auto earlier = left.find(id);
        const auto later = right.find(id);
        if (later == right.end()) {
            removed.push_back(named_summary(id, *earlier->second));
        } else if (earlier == left.end()) {
            added.push_back(named_summary(id, *later->second));
        } else {
            Comparison comparison = compare(report_of(*earlier->second), report_of(*later->second));
            if (comparison.review_required) {
                Value entry = Value::object();
                entry.set("id", id);
                entry.set("comparison", std::move(comparison.details));
                changed.push_back(std::move(entry));
            } else {
                (comparison.build_changed ? rebuilt : unchanged).push_back(id);
            }
        }
    }
    const bool open = unresolved(before) || unresolved(after);
    result.review_required =
        open || !removed.as_array().empty() || !added.as_array().empty() || !changed.as_array().empty();

    Value& out = result.details;
    out.set("review_required", result.review_required);
    out.set("unresolved_obligations", open);
    out.set("removed", std::move(removed));
    out.set("added", std::move(added));
    out.set("changed", std::move(changed));
    out.set("build_provenance_only", std::move(rebuilt));
    out.set("unchanged", std::move(unchanged));
    return result;
}

} // namespace cppl::devtools
