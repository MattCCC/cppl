#pragma once

// Trust reports as tools read them: the JSON document `cppl
// --cppl-emit-trust-report=<file>` writes (docs/TRUST.md 36), read as untrusted
// input, summarized and compared. Nothing here checks a proof: a report is what
// the compiler said of one compile.

#include "cppl/json/json.hpp"

#include <filesystem>
#include <string>
#include <string_view>

namespace cppl::devtools {

// Parses JSON a file holds, refusing an object that names a member twice.
// Throws Failure.
[[nodiscard]] json::Value parse_document(std::string_view text);

// Indented JSON, for a person to read.
[[nodiscard]] std::string indented(const json::Value& value);

// Refuses, with Failure, a value that is not a trust report of a version this
// tool knows or that lacks a field it reads.
void check_report(const json::Value& report);

[[nodiscard]] json::Value load_report(const std::filesystem::path& path);

[[nodiscard]] json::Value summarize(const json::Value& report);

struct Comparison {
    json::Value details;
    // Claims, trust boundaries, counts or configuration differ.
    bool review_required = false;
    // The build records differ, if only in the revision they were built from.
    bool build_changed = false;
};

// Compares whole records, so a claim that moved or changed what it rests on
// shows as one removed and one added. Equal reports do not show equal sources.
[[nodiscard]] Comparison compare(const json::Value& before, const json::Value& after);

// An SVG badge of one report's counts. It attests nothing.
[[nodiscard]] std::string badge(const json::Value& report);

} // namespace cppl::devtools
