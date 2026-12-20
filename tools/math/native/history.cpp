// Scheduling and provenance only. A matching name is insufficient: preserve
// the entire statement and keep results from each attempt together.
#include "commands.hpp"
#include "io.hpp"

#include <algorithm>
#include <cstddef>
#include <filesystem>
#include <iostream>
#include <map>
#include <set>
#include <string>
#include <string_view>
#include <utility>
#include <vector>

namespace math {
namespace {
using Rows = std::vector<Strings>;
using Index = std::map<string, Strings>;
const Strings modes{"guard", "conditional", "disjunction", "dual", "logic", "quantified", "ordered"};
const string header = "source\tid\tlaw_sha256\t" + join(modes, "\t");
const Set allowed{"unchanged",
                  "passed",
                  "duplicate",
                  "name-collision",
                  "kernel-rejection",
                  "resource-limit",
                  "unsupported-semantics"};
bool hash_format(const string& s) {
    return s.size() == 64 && s.find_first_not_of("0123456789abcdef") == string::npos;
}
Rows read(const Path& file, size_t fields = 0) {
    Rows result;
    auto accept = [&](string_view line) {
        auto f = split(line);
        check((!fields || f.size() == fields) && std::none_of(f.begin(), f.end(), [](auto& v) { return v.empty(); }),
              "invalid row " + file.string());
        result.push_back(std::move(f));
    };
    if (file.extension() == ".gz")
        compressed(file, accept);
    else {
        const auto text = contents(file);
        if (!text.empty()) {
            check(text.back() == '\n', "missing newline in " + file.string());
            for (auto& line : split(string_view(text).substr(0, text.size() - 1), '\n'))
                accept(line);
        }
    }
    return result;
}
string key(const Strings& f, size_t start = 0) {
    return f.at(start) + "\t" + f.at(start + 1);
}
Index keyed(const Rows& rows) {
    Index table;
    for (const auto& f : rows) {
        check(f.size() >= 2, "missing record key");
        auto k = key(f);
        check(table.emplace(k, Strings(f.begin() + 2, f.end())).second, "duplicate " + k);
    }
    return table;
}
Index rejected(const Path& dir) {
    Rows out;
    for (auto& row : read(dir / "rejected", 4))
        if (row[0] == "kernel-rejection")
            out.emplace_back(row.begin() + 1, row.end());
    return keyed(out);
}
Index replay(const Path& path, const Index& candidates, bool all = false, bool retry = false, bool ledger = false) {
    Rows checked;
    for (auto f : read(path / "review", 3)) {
        f.push_back(retry ? "passed" : "replayed");
        checked.push_back(std::move(f));
    }
    for (const auto& f : read(path / "rejected", 4)) {
        check(!all && (f[0] == "kernel-rejection" || f[0] == "resource-limit" ||
                       (retry && f[0] == "unsupported-semantics") || (ledger && f[0] == "cpp-semantic")),
              "unexpected replay status " + key(f, 1));
        checked.push_back({f[1], f[2], f[3], f[0]});
    }
    const auto results = keyed(checked);
    check(results.size() == candidates.size(), "incomplete replay");
    for (auto& [k, c] : candidates)
        check(results.at(k)[0] == c.at(0), "mismatched replay " + k);
    return results;
}
void capture(const Strings& args) {
    check(args.size() == 11, "capture arguments");
    const Path db = args[1], input = args[2], discovery = args[3], packet = input / "handoff";
    auto attempts = keyed(read(input / "candidates", 3));
    auto before = replay(args[4], attempts), after = replay(args[5], attempts);
    Index timed;
    for (auto& [k, v] : after)
        if (v[1] == "resource-limit")
            timed.emplace(k, v);
    auto slow = replay(args[6], timed);
    string report;
    for (auto& [k, v] : attempts)
        report += k + "\t" + digest(v.at(0)) + "\t" + before.at(k)[1] + "\t" + after.at(k)[1] + "\t" +
                  (slow.contains(k) ? slow.at(k)[1] : "-") + "\n";
    auto selected = keyed(read(packet / "candidates", 3)), selection = keyed(read(packet / "selection.tsv", 2)),
         decisions = keyed(read(args[9], 4)), first = keyed(read(input / "final/candidates", 3)),
         latest = keyed(read(discovery / "candidates", 3));
    Set additions;
    for (auto& f : read(db / "additions", 7))
        check(additions.insert(key(f, 1)).second, "duplicate addition");
    std::map<string, string> origins;
    for (auto& f : read(db / "queue.tsv.gz", 6)) {
        if (f[0] != "candidate")
            continue;
        string k = f[2] + "\t" + f[5];
        check(first.contains(k) && origins.emplace(k, f[3]).second, "missing origin " + k);
    }
    check(origins.size() == first.size() && selected.size() == selection.size() && selected.size() == decisions.size(),
          "incomplete selection");
    replay(args[10], selected, true);
    replay(args[7], selected, true);
    Index now;
    string plan;
    for (auto& [k, v] : selected) {
        check(selection.contains(k) && first.at(k) == v, "changed selection " + k);
        const auto& id = origins.at(k);
        check(additions.erase((k.starts_with("lean\t") ? "lean\t" : "rocq\t") + id) == 1, "missing addition " + k);
        now.emplace(k, latest.at(k));
        plan += k + "\t" + join(decisions.at(k), "\t") + "\t" + id + "\t" + digest(v[0]) + "\t" +
                digest(latest.at(k)[0]) + "\n";
    }
    check(additions.empty(), "excess additions");
    replay(args[8], now, true);
    save(db / "attempts.tsv", report);
    save(db / "selection.tsv", plan);
}
} // namespace
void handoff(const Strings& args) {
    check(!args.empty(), "handoff mode");
    if (args[0] == "capture")
        return capture(args);
    const bool audit = args[0] == "check";
    check((audit && args.size() == 4) || (args[0] == "extract" && args.size() == 3), "handoff arguments");
    auto selection = read(Path(args[1]) / "selection.tsv", 7);
    (void)keyed(selection);
    auto candidates = keyed(read(Path(args[2]) / (audit ? "review" : "candidates"), 3));
    std::map<string, string> laws;
    if (audit)
        for (auto& f : read(args[3], 2))
            check(laws.emplace(f[0], f[1]).second, "duplicate published law");
    string output;
    for (auto& f : selection) {
        auto k = key(f);
        const auto& status = f[2];
        const auto& target = f[3];
        const auto& law = candidates.at(k)[0];
        check(hash_format(f[5]) && digest(law) == f[6], "changed or absent " + k);
        if (status == "added" || status == "published")
            check(target == f[1] && (!audit || laws.at(f[1]) == law), "missing law " + k);
        else if (status == "equivalent" || status == "stronger")
            check(target != f[1] && (!audit || laws.contains(target)), "invalid comparison " + k);
        else
            check((status == "projection" || status == "numeral") && target == "-", "invalid handoff " + k);
        output += k + "\t" + law + "\n";
    }
    if (audit)
        std::cout << selection.size() << " checked handoff records\n";
    else
        std::cout << output;
}
void retry_history(const Strings& args) {
    check(args.size() == 2, "retry-history REPLAY DATABASE");
    const Path db = args[1];
    Set wanted;
    for (auto& [k, v] : rejected(args[0]))
        wanted.insert(k + "\t" + digest(v[0]));
    std::map<string, string> matches;
    rows(db / "files.sha256", [&](const string& line) {
        check(line.size() > 66 && line.substr(64, 2) == "  ", "hash manifest");
        const auto file = line.substr(66);
        if (!file.ends_with(".tsv.gz") ||
            file.find_first_not_of("abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ0123456789_.-") != string::npos)
            return;
        check(digest(contents(db / file)) == line.substr(0, 64), "wrong history " + file);
        bool first = true, eligible = false;
        compressed(db / file, [&](string_view text) {
            if (first) {
                first = false;
                eligible = text == header;
                return;
            }
            if (!eligible)
                return;
            auto f = split(text);
            check(f.size() == 10, "retry fields");
            auto id = key(f) + "\t" + f[2];
            if (wanted.contains(id))
                matches[id] = text;
        });
    });
    std::cout << header << '\n';
    for (auto& [id, line] : matches)
        std::cout << line << '\n';
    std::cerr << matches.size() << " already attempted, " << wanted.size() - matches.size() << " pending\n";
}
void retry_index(const Strings& args) {
    check(args.size() == modes.size() + 1, "retry-index PRIOR MODE_DIRS...");
    auto original = rejected(args[0]);
    std::map<string, std::map<string, string>> results;
    for (size_t j = 1; j < args.size(); ++j) {
        Path dir = args[j];
        const auto page = read(dir / "page.tsv", 3);
        check(page.size() == 1 && page[0][2] == "0" && number(page[0][1]) >= original.size(), "invalid page");
        const auto& mode = page[0][0];
        check(std::find(modes.begin(), modes.end(), mode) != modes.end() && !results.contains(mode), "retry mode");
        check(keyed(read(dir / "original.tsv", 3)) == original, "mismatched original");
        auto changed = keyed(read(dir / "changed.tsv", 3)), candidates = keyed(read(dir / "candidates", 3));
        auto& status = results[mode];
        auto record = [&](const string& k, const string& reason) {
            check(changed.at(k) != original.at(k) && status.emplace(k, reason).second, "invalid retry " + k);
        };
        for (auto& row : read(dir / "aliases")) {
            const auto k = key(row);
            check(!candidates.contains(k) && (row.at(2) == "duplicate" || row.at(2) == "name-collision"), "alias");
            record(k, row[2]);
        }
        if (!candidates.empty()) {
            auto replayPath = read(dir / "replay");
            check(!replayPath.empty(), "missing replay");
            for (const auto& [k, v] : replay(replayPath[0][0], candidates, false, true)) {
                check(changed.at(k) == candidates.at(k), "changed candidate");
                record(k, v[1]);
            }
        }
        check(status.size() == changed.size(), "incomplete retry");
    }
    std::cout << header << '\n';
    for (auto& [k, v] : original) {
        std::cout << k << '\t' << digest(v[0]);
        for (auto& mode : modes) {
            auto& table = results.at(mode);
            std::cout << '\t' << (table.contains(k) ? table.at(k) : "unchanged");
        }
        std::cout << '\n';
    }
}
void retry_report(const Strings& args) {
    check(args.size() >= 2 && args.size() <= 5, "retry-report HISTORY REPLAY [GROUP LIMIT OFFSET]");
    const string group = args.size() > 2 ? args[2] : "";
    const size_t limit = args.size() > 3 ? number(args[3]) : 32, offset = args.size() > 4 ? number(args[4]) : 0;
    check(limit >= 1 && limit <= 9999 && offset <= 999999999 &&
              Set{"", "matching", "delta", "new", "changed", "review", "timeout", "no-form", "failed"}.contains(group),
          "report bounds");
    auto table = read(args[0], 10);
    check(!table.empty() && join(table.front(), "\t") == header, "retry schema");
    table.erase(table.begin());
    for (const auto& row : table) {
        check(hash_format(row[2]), "invalid digest");
        for (size_t j = 3; j < row.size(); ++j)
            check(allowed.contains(row[j]), "retry outcome");
    }
    const auto history = keyed(table);
    std::map<string, size_t> counts;
    for (auto& [k, v] : rejected(args[1])) {
        auto id = digest(v[0]);
        string kind;
        Strings found;
        if (!history.contains(k))
            kind = "new";
        else if (history.at(k)[0] != id)
            kind = "changed";
        else {
            const auto& prev = history.at(k);
            if (group == "matching")
                std::cout << k << '\t' << join(prev, "\t") << '\n';
            bool passed = std::find(prev.begin() + 1, prev.end(), "passed") != prev.end();
            bool limited = std::find(prev.begin() + 1, prev.end(), "resource-limit") != prev.end();
            bool unchanged = std::all_of(prev.begin() + 1, prev.end(), [](auto& s) { return s == "unchanged"; });
            kind = passed ? "review" : limited ? "timeout" : unchanged ? "no-form" : "failed";
            for (size_t j = 0; j < modes.size(); ++j)
                if (prev[j + 1] == (passed ? "passed" : "resource-limit"))
                    found.push_back(modes[j]);
        }
        auto pos = counts[kind]++;
        if (group == "delta" && (kind == "new" || kind == "changed"))
            std::cout << k << '\n';
        if (group == kind && pos >= offset && pos < offset + limit)
            std::cout << k << '\t' << csv(found) << '\n';
    }
    if (group.empty())
        for (auto& [kind, n] : counts)
            std::cout << kind << '\t' << n << '\n';
}
// Historical refusals can have different full and surface names. Join
// on both keys and exact text. This index never authorizes proof reuse.
void proof_ledger(const Strings& args) {
    check(args.size() == 3, "proof-ledger INPUT RUN OUT");
    const Path input = args[0], run = args[1], out = args[2];
    const auto source = keyed(read(input / "candidates", 3));
    const auto candidates = keyed(read(out / "candidates", 3));
    const auto results = replay(run, candidates, false, true, true);
    Index requests, origins;
    for (const auto& row : read(input / "selected", 6)) {
        check(row[0] == "proof" && requests.emplace(key(row, 2), Strings{row[1], row[4]}).second,
              "duplicate or invalid proof request");
    }
    for (const auto& row : read(input / "origins", 6)) {
        const auto id = key(row, 2);
        const auto law = row[2] + "\t" + row[5];
        check(row[0] == "candidate" && row[1] == "unverified" && source.contains(law) && requests.at(id)[1] == row[4] &&
                  origins.emplace(law, Strings{row[3], row[4], requests.at(id)[0]}).second,
              "invalid candidate mapping " + id);
        requests.erase(id);
    }
    check(requests.empty() && origins.size() == source.size(), "incomplete candidate mapping");

    // An evidence identifier names the exact batch independently checked
    // by reconstruct.sh. Reject stale or misassociated batch material.
    std::map<string, string> batches;
    for (const auto& item : std::filesystem::directory_iterator(run)) {
        if (!item.path().filename().string().starts_with("group-") || item.path().extension() != ".work")
            continue;
        const auto rows = read(item.path() / "pending", 3);
        if (rows.empty())
            continue;
        const auto evidence = contents(item.path() / "batch.ev");
        check(!evidence.empty(), "empty proof batch");
        const auto id = digest(evidence);
        string text;
        for (const auto& row : rows) {
            const auto law = key(row);
            check(results.at(law)[1] == "passed" && row[2] == results.at(law)[0] && batches.emplace(law, id).second,
                  "proof batch mismatch " + law);
            text += row[2] + "\n";
        }
        check(contents(item.path() / "batch.cpp") == text, "proof batch source changed");
    }
    const auto original = keyed(read(out / "original.decisions", 4));
    const auto translated = keyed(read(out / "translated.decisions", 4));
    check(original.size() == batches.size() && translated.size() == batches.size(), "incomplete duplicate review");
    for (const auto& [law, row] : results) {
        const auto& origin = origins.at(law);
        check(source.at(law)[0] == row[0], "statement drift " + law);
        const bool passed = row[1] == "passed";
        const Strings missing{"-", "-"};
        const auto& first = passed ? original.at(law) : missing;
        const auto& second = passed ? translated.at(law) : missing;
        const auto status = !passed ? row[1] : first[0] != "review" ? first[0] : second[0];
        std::cout << law << '\t' << join(origin, "\t") << '\t' << digest(row[0]) << '\t' << status << '\t'
                  << join(first, "\t") << '\t' << join(second, "\t") << '\t' << (passed ? batches.at(law) : "-")
                  << '\n';
    }
}
} // namespace math
