// What `cppl check --cppl-coverage` prints: each unit's entries and the claims
// that reference, exercise or constrain them, as text or as the
// `cppl-coverage-1` document. Nothing here decides anything.

#include "coverage.hpp"
#include "cppl/driver/coverage.hpp"
#include "cppl/obligations/status.hpp"
#include "cppl/source/location.hpp"
#include "report_json.hpp"

#include <cstddef>
#include <ostream>
#include <string>
#include <utility>
#include <vector>

namespace cppl::driver::detail {

namespace {

std::string at(const source::SourceLocation& where) {
    if (where.file.empty()) {
        return {};
    }
    return where.file + ":" + std::to_string(where.line) + ":" + std::to_string(where.column);
}

// A claim as a reader finds it: its kind and subject, and its status unless
// it is PROVEN.
std::string named(const CoverageClaim& claim) {
    std::string text = std::string(spelled(claim.kind)) + " " + claim.subject;
    if (claim.status.has_value() && *claim.status != obligations::Status::Proven) {
        text += " [" + obligations::describe(*claim.status) + "]";
    }
    return text;
}

void uses(const char* heading, const std::vector<CoverageUse>& list, const std::vector<CoverageClaim>& claims,
          std::ostream& out) {
    if (list.empty()) {
        return;
    }
    out << "    " << heading << ":";
    const char* separator = " ";
    for (const CoverageUse& use : list) {
        out << separator << named(claims[use.claim]) << " (" << describe(use.link);
        if (const std::string where = at(use.at); !where.empty()) {
            out << ", " << where;
        }
        out << ")";
        separator = "; ";
    }
    out << "\n";
}

void summary(const UnitCoverage& unit, std::ostream& out) {
    std::size_t constrained = 0;
    std::size_t exercised = 0;
    std::size_t referenced = 0;
    std::size_t unreferenced = 0;
    for (const CoverageEntry& entry : unit.coverage.entries) {
        if (!entry.constrained.empty()) {
            ++constrained;
        } else if (!entry.exercised.empty()) {
            ++exercised;
        } else if (!entry.referenced.empty()) {
            ++referenced;
        } else {
            ++unreferenced;
        }
    }
    out << unit.file << ": " << unit.coverage.entries.size() << " entries: " << constrained << " constrained, "
        << exercised << " exercised and not constrained, " << referenced << " referenced only, " << unreferenced
        << " not referenced\n";
}

void uses_json(Writer& json, const char* name, const std::vector<CoverageUse>& list) {
    json.key(name);
    json.begin_array();
    for (const CoverageUse& use : list) {
        json.begin_object();
        json.key("claim");
        json.number(use.claim);
        json.key("link");
        json.string(describe(use.link));
        json.key("location");
        location(json, use.at);
        json.end_object();
    }
    json.end_array();
}

void entry_json(Writer& json, const CoverageEntry& entry) {
    json.begin_object();
    json.key("kind");
    json.string(describe(entry.kind));
    json.key("owner");
    optional_string(json, entry.owner);
    json.key("name");
    json.string(entry.name);
    json.key("aliases");
    json.begin_array();
    for (const std::string& alias : entry.aliases) {
        json.string(alias);
    }
    json.end_array();
    json.key("declaration");
    if (entry.declaration.file.empty()) {
        json.null();
    } else {
        location(json, entry.declaration);
    }
    json.key("exported");
    json.boolean(entry.exported);
    uses_json(json, "referenced", entry.referenced);
    uses_json(json, "exercised", entry.exercised);
    uses_json(json, "constrained", entry.constrained);
    json.end_object();
}

} // namespace

void print_coverage(const std::vector<UnitCoverage>& units, bool complete, std::ostream& out) {
    for (const UnitCoverage& unit : units) {
        summary(unit, out);
        for (const CoverageEntry& entry : unit.coverage.entries) {
            out << "  " << describe(entry.kind) << " " << entry.name;
            for (const std::string& alias : entry.aliases) {
                out << " = " << alias;
            }
            if (entry.exported) {
                out << " (exported)";
            }
            if (entry.referenced.empty() && entry.exercised.empty() && entry.constrained.empty()) {
                out << ": no claim names it\n";
                continue;
            }
            out << "\n";
            uses("constrained", entry.constrained, unit.coverage.claims, out);
            uses("exercised", entry.exercised, unit.coverage.claims, out);
            uses("referenced", entry.referenced, unit.coverage.claims, out);
        }
    }
    if (!complete) {
        out << "coverage is incomplete: a unit was refused before all of its claims were verified\n";
    }
}

void print_coverage_json(const std::vector<UnitCoverage>& units, bool complete, std::ostream& out) {
    Writer json;
    json.begin_object();
    json.key("schema");
    json.string("cppl-coverage-1");
    json.key("complete");
    json.boolean(complete);
    json.key("units");
    json.begin_array();
    for (const UnitCoverage& unit : units) {
        json.begin_object();
        json.key("file");
        json.string(unit.file);
        json.key("claims");
        json.begin_array();
        for (const CoverageClaim& claim : unit.coverage.claims) {
            json.begin_object();
            json.key("kind");
            json.string(spelled(claim.kind));
            json.key("subject");
            json.string(claim.subject);
            json.key("location");
            location(json, claim.location);
            json.key("status");
            optional_string(json, claim.status.has_value() ? obligations::describe(*claim.status) : std::string{});
            json.end_object();
        }
        json.end_array();
        json.key("entries");
        json.begin_array();
        for (const CoverageEntry& entry : unit.coverage.entries) {
            entry_json(json, entry);
        }
        json.end_array();
        json.end_object();
    }
    json.end_array();
    json.end_object();
    out << std::move(json).take();
}

} // namespace cppl::driver::detail
