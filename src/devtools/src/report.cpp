#include "cppl/devtools/report.hpp"

#include "cppl/devtools/files.hpp"
#include "cppl/json/json.hpp"

#include <algorithm>
#include <array>
#include <cmath>
#include <cstddef>
#include <cstdint>
#include <filesystem>
#include <map>
#include <set>
#include <string>
#include <string_view>
#include <utility>
#include <vector>

namespace cppl::devtools {

namespace {

using json::Value;

// What a claim rests on, each a list of records.
constexpr std::array kClosures = {"trusted_laws",   "unsafe_blocks",      "library_models",
                                  "runtime_checks", "imported_contracts", "proof_dependencies"};
// The trust boundaries a report lists apart from its claims.
constexpr std::array kBoundaries = {"trusted_laws",    "imported_contracts",
                                    "unsafe_regions",  "runtime_validation_sites",
                                    "trusted_solvers", "directly_trusted_automation"};
constexpr std::array kBuildFields = {
    "compiler",         "verification_semantics",   "kernel", "formal_core", "target", "language", "clang",
    "runtime_compiler", "verifier_semantics_digest"};
// Where a compiler came from, not what it does.
constexpr std::array kProvenance = {"source_revision", "source_tag", "source_tree", "compiler_build"};
constexpr std::array<std::string_view, 6> kStatuses = {"PROVEN", "TRUSTED",    "UNRESOLVED",
                                                       "UNSAFE", "UNVERIFIED", "RUNTIME-CHECKED"};

template <typename Range> bool holds(const Range& range, std::string_view name) {
    return std::ranges::any_of(range, [&](std::string_view entry) { return entry == name; });
}

void refuse_duplicates(const Value& value) {
    if (value.is_array()) {
        std::ranges::for_each(value.as_array(), refuse_duplicates);
    } else if (value.is_object()) {
        std::set<std::string_view> names;
        for (const auto& [name, member] : value.as_object()) {
            if (!names.insert(name).second) {
                throw Failure("the JSON names a member twice: '" + name + "'");
            }
            refuse_duplicates(member);
        }
    }
}

void require(bool condition, const std::string& what) {
    if (!condition) {
        throw Failure("not a trust report this tool reads: " + what);
    }
}

const Value& member(const Value& object, std::string_view name) {
    const Value* found = object.find(name);
    require(found != nullptr, "no '" + std::string(name) + "'");
    return *found;
}

bool text(const Value& value) {
    return value.is_string() && !value.as_string().empty();
}

bool natural(const Value& value) {
    constexpr double kLargestExact = 9007199254740991.0;
    return value.is_number() && value.as_number() >= 0 && value.as_number() <= kLargestExact &&
           value.as_number() == std::floor(value.as_number());
}

bool records(const Value& value) {
    return value.is_array() && std::ranges::all_of(value.as_array(), &Value::is_object);
}

bool boolean_or_null(const Value& value) {
    return value.is_boolean() || value.is_null();
}

bool hexadecimal(std::string_view value, std::size_t length) {
    return value.size() == length && value.find_first_not_of("0123456789abcdef") == std::string_view::npos;
}

void check_claim(const Value& claim) {
    require(text(member(claim, "kind")) && text(member(claim, "subject")), "a claim names no kind or subject");
    require(hexadecimal(claim.find_string("identity").value_or(""), 64), "a claim's identity is malformed");
    require(holds(kStatuses, claim.find_string("status").value_or("")), "a claim's status is unknown");
    const Value& symbol = member(claim, "symbol");
    require(symbol.is_null() || text(symbol), "a claim's symbol is malformed");
    const Value& location = member(claim, "location");
    require(text(member(location, "file")) && natural(member(location, "line")) && natural(member(location, "column")),
            "a claim's location is malformed");
    for (const char* field : {"assumption_free", "trusted_closure_empty", "vacuous"}) {
        require(boolean_or_null(member(claim, field)), std::string("a claim's '") + field + "' is malformed");
    }
    static_cast<void>(member(claim, "correctness"));
    for (const char* closure : kClosures) {
        require(records(member(claim, closure)), std::string("a claim's '") + closure + "' is malformed");
    }
}

// The value with every object's members in order of name, so two values that
// differ only in that order write the same text.
Value ordered(const Value& value) {
    if (value.is_array()) {
        json::Array items;
        for (const Value& item : value.as_array()) {
            items.push_back(ordered(item));
        }
        return {std::move(items)};
    }
    if (value.is_object()) {
        json::Object members;
        for (const auto& [name, entry] : value.as_object()) {
            members.emplace_back(name, ordered(entry));
        }
        std::ranges::sort(members, {}, &std::pair<std::string, Value>::first);
        return {std::move(members)};
    }
    return value;
}

bool same(const Value& left, const Value& right) {
    return ordered(left).dump() == ordered(right).dump();
}

template <typename Predicate> Value members_where(const Value& object, Predicate keep) {
    Value out = Value::object();
    for (const auto& [name, entry] : object.as_object()) {
        if (keep(name)) {
            out.set(name, entry);
        }
    }
    return out;
}

using Multiset = std::map<std::string, std::vector<const Value*>>;

Multiset counted(const Value& array) {
    Multiset out;
    for (const Value& record : array.as_array()) {
        out[ordered(record).dump()].push_back(&record);
    }
    return out;
}

// The records of `left` beyond those `right` has an equal of.
Value beyond(const Multiset& left, const Multiset& right) {
    Value out = Value::array();
    for (const auto& [key, copies] : left) {
        const auto match = right.find(key);
        for (std::size_t index = match == right.end() ? 0 : match->second.size(); index < copies.size(); ++index) {
            out.push_back(*copies[index]);
        }
    }
    return out;
}

// What was removed and added between two lists of records.
Value delta(const Value& before, const Value& after, bool& changed) {
    const Multiset left = counted(before);
    const Multiset right = counted(after);
    Value removed = beyond(left, right);
    Value added = beyond(right, left);
    changed = changed || !removed.as_array().empty() || !added.as_array().empty();
    Value out = Value::object();
    out.set("removed", std::move(removed));
    out.set("added", std::move(added));
    return out;
}

std::int64_t claims_where(const Value& report, const std::string& field, const Value& expected) {
    return std::ranges::count_if(report.find("claims")->as_array(),
                                 [&](const Value& claim) { return claim.find(field)->dump() == expected.dump(); });
}

void write_indented(const Value& value, std::size_t depth, std::string& out) {
    const std::string margin(2 * (depth + 1), ' ');
    const std::string closing(2 * depth, ' ');
    if (value.is_array() && !value.as_array().empty()) {
        std::string_view separator = "[\n";
        for (const Value& item : value.as_array()) {
            out.append(separator).append(margin);
            write_indented(item, depth + 1, out);
            separator = ",\n";
        }
        out.append("\n").append(closing).append("]");
    } else if (value.is_object() && !value.as_object().empty()) {
        std::string_view separator = "{\n";
        for (const auto& [name, entry] : value.as_object()) {
            out.append(separator).append(margin).append(Value(name).dump()).append(": ");
            write_indented(entry, depth + 1, out);
            separator = ",\n";
        }
        out.append("\n").append(closing).append("}");
    } else {
        out += value.dump();
    }
}

} // namespace

Value parse_document(std::string_view text) {
    try {
        Value value = json::parse(text);
        refuse_duplicates(value);
        return value;
    } catch (const json::Error& error) {
        throw Failure(std::string("not JSON this tool reads: ") + error.what());
    }
}

std::string indented(const Value& value) {
    std::string out;
    write_indented(value, 0, out);
    return out;
}

void check_report(const Value& report) {
    require(report.find_string("format") == "cppl-trust-report", "its format is not 'cppl-trust-report'");
    const double version = report.find_number("version").value_or(0);
    require(version == 1 || version == 2, "its version is neither 1 nor 2");
    require(report.find_string("string_encoding") == "percent", "its string encoding is unknown");

    const Value& build = member(report, "build");
    for (const char* field : kBuildFields) {
        require(text(member(build, field)), std::string("its build record's '") + field + "' is malformed");
    }
    const Value& flags = member(build, "semantic_flags");
    require(flags.is_array() && std::ranges::all_of(flags.as_array(), text), "its semantic flags are malformed");

    const Value& counts = member(report, "counts");
    require(counts.is_object(), "its counts are malformed");
    for (const auto& [name, count] : counts.as_object()) {
        require(natural(count), "its count '" + name + "' is malformed");
    }
    static_cast<void>(member(counts, "unresolved_obligations"));

    const Value* memory = report.find("memory_safety");
    require((memory != nullptr) == (version == 2), "only version 2 states a memory safety claim, and it must");
    if (memory != nullptr) {
        require(text(member(*memory, "claim")) && text(member(*memory, "scope")),
                "its memory safety claim is malformed");
    }

    const Value& claims = member(report, "claims");
    require(records(claims), "its claims are malformed");
    std::ranges::for_each(claims.as_array(), check_claim);
    for (const char* boundary : kBoundaries) {
        require(records(member(report, boundary)), std::string("its '") + boundary + "' is malformed");
    }

    const Value& translation = member(report, "trusted_translation");
    const Value& components = member(translation, "components");
    require(member(translation, "verified").is_boolean() && components.is_array() &&
                std::ranges::all_of(components.as_array(), text),
            "its trusted translation is malformed");
    require(text(member(report, "implementation_binding")) && text(member(report, "interface_provenance")),
            "its binding or provenance is malformed");
    static_cast<void>(member(report, "unverified_ffi_boundaries"));
}

Value load_report(const std::filesystem::path& path) {
    Value report = parse_document(read_text(path));
    check_report(report);
    return report;
}

Value summarize(const Value& report) {
    const std::int64_t proven = claims_where(report, "status", "PROVEN");
    const auto total = static_cast<std::int64_t>(report.find("claims")->as_array().size());
    Value out = Value::object();
    out.set("report_version", *report.find("version"));
    out.set("build", *report.find("build"));
    out.set("claims", total);
    out.set("proven", proven);
    out.set("not_proven", total - proven);
    out.set("assumption_free", claims_where(report, "assumption_free", true));
    out.set("vacuous", claims_where(report, "vacuous", true));
    out.set("unresolved_obligations", *report.find("counts")->find("unresolved_obligations"));
    out.set("counts", *report.find("counts"));
    const Value* memory = report.find("memory_safety");
    out.set("memory_safety", memory == nullptr ? Value() : *memory);
    out.set("trusted_translation", *report.find("trusted_translation"));
    out.set("implementation_binding", *report.find("implementation_binding"));
    out.set("interface_provenance", *report.find("interface_provenance"));
    out.set("scope", "one compiler report, not project coverage or an attestation");
    return out;
}

Comparison compare(const Value& before, const Value& after) {
    const auto configuration = [](const Value& report) {
        return members_where(*report.find("build"), [](std::string_view name) { return !holds(kProvenance, name); });
    };
    const auto remainder = [](const Value& report) {
        return members_where(report, [](std::string_view name) {
            return name != "claims" && name != "build" && !holds(kBoundaries, name);
        });
    };
    const bool comparable = same(configuration(before), configuration(after));
    const bool metadata_changed = !same(remainder(before), remainder(after));

    Comparison result;
    result.build_changed = !same(*before.find("build"), *after.find("build"));
    result.review_required = !comparable || metadata_changed;
    Value claims = delta(*before.find("claims"), *after.find("claims"), result.review_required);
    Value boundaries = Value::object();
    for (const char* boundary : kBoundaries) {
        boundaries.set(boundary, delta(*before.find(boundary), *after.find(boundary), result.review_required));
    }

    Value& out = result.details;
    out.set("review_required", result.review_required);
    out.set("comparable_build", comparable);
    out.set("build_provenance_changed", result.build_changed);
    out.set("metadata_changed", metadata_changed);
    out.set("claims", std::move(claims));
    out.set("boundaries", std::move(boundaries));
    out.set("before", summarize(before));
    out.set("after", summarize(after));
    return result;
}

std::string badge(const Value& report) {
    const Value summary = summarize(report);
    // Counts only: nothing the report spells reaches the markup.
    const std::string detail =
        summary.find("proven")->dump() + " proven · " + summary.find("unresolved_obligations")->dump() + " unresolved";
    const std::string title = "CPPL report: " + detail + "; report scope only";
    return R"(<svg xmlns="http://www.w3.org/2000/svg" width="320" height="24" role="img" aria-label=")" + title +
           R"("><title>)" + title +
           R"(</title><rect width="320" height="24" rx="4" fill="#454b54"/>)"
           R"(<rect x="99" width="221" height="24" fill="#53677c"/>)"
           R"(<g fill="#fff" font-family="Verdana,sans-serif" font-size="11" text-anchor="middle">)"
           R"(<text x="49" y="16">CPPL report</text><text x="209" y="16">)" +
           detail + "</text></g></svg>\n";
}

} // namespace cppl::devtools
