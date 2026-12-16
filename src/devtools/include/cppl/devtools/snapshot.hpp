#pragma once

// A snapshot: the trust reports of a named set of translation units, kept as
// one file to compare a later set with. It collects what it is given and
// claims nothing of a whole program.

#include "cppl/json/json.hpp"

#include <filesystem>

namespace cppl::devtools {

inline constexpr int kSnapshotVersion = 1;

// Reads a manifest, `[{"id": <name>, "path": <report file>}, ...]`, and every
// report it names. Throws Failure when any is missing, named twice or refused.
[[nodiscard]] json::Value capture_snapshot(const std::filesystem::path& manifest);

// Reads a snapshot, refusing one whose reports are not those it was written
// with. The digests detect damage, not a forger, who would recompute them.
[[nodiscard]] json::Value load_snapshot(const std::filesystem::path& path);

[[nodiscard]] json::Value summarize_snapshot(const json::Value& snapshot);

struct SnapshotComparison {
    json::Value details;
    // A unit was added, removed or changed, or an obligation is unresolved.
    bool review_required = false;
};

[[nodiscard]] SnapshotComparison compare_snapshots(const json::Value& before, const json::Value& after);

} // namespace cppl::devtools
