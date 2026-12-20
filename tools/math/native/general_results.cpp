// SPEC: SCHEMA-041..048. Scheduling records only. Evidence is replayed by
// the independent checker. Neither hashes nor shape matches prove a Law.
#include "commands.hpp"
#include "io.hpp"
#include "review.hpp"

#include <algorithm>
#include <cstddef>
#include <filesystem>
#include <fstream>
#include <iostream>
#include <map>
#include <optional>
#include <stdexcept>
#include <string>
#include <vector>

namespace math {
namespace {
struct Finding {
    string id, text, status, evidence, issuer;
};
using Ledger = std::map<string, Finding>;
const Set failures{"cpp-semantic", "cppl-syntax", "kernel-rejection", "resource-limit", "unsupported-semantics"};
void trial(const Path& job, Ledger& ledger, const Path& out) {
    const auto identity = split(contents(job / "binaries.sha256"), ' ');
    check(!identity.empty() && identity.front().size() == 64, "missing compiler digest");
    const auto& issuer = identity.front();
    Set completed;
    // Keep evidence for all members of a checked batch, even when some
    // have since become aliases. The final index only counts current text.
    for (const auto& item : std::filesystem::directory_iterator(job)) {
        const auto& dir = item.path();
        if (!dir.filename().string().ends_with(".work") || !std::filesystem::is_regular_file(dir / "replay"))
            continue;
        const auto evidence = contents(dir / "batch.ev");
        const auto id = digest(evidence);
        check(!evidence.empty(), "empty batch evidence");
        Strings cpp, names;
        rows(dir / "pending", [&](const string& line) {
            const auto v = split(line);
            check(v.size() == 3 && v[2].starts_with("law " + v[1] + "(") && completed.insert(line).second,
                  "duplicate or mismatched replay member");
            cpp.push_back(v[2]);
            names.push_back(v[1]);
            auto& current = ledger[line];
            check(current.status != "replayed", "repeated success, use a delta");
            current = {v[0], v[2], "replayed", id, issuer};
        });
        check(!cpp.empty() && contents(dir / "batch.cpp") == join(cpp, "\n") + "\n", "batch source drift");
        std::sort(names.begin(), names.end());
        check(contents(dir / "names") == join(names, "\n") + "\n", "batch name drift");
        const auto dest = out / "proofs" / id;
        check(std::filesystem::create_directory(dest), "duplicate proof batch");
        save(dest / "batch.cpp", join(cpp, "\n") + "\n");
        save(dest / "batch.ev", evidence);
        save(dest / "names", join(names, "\n") + "\n");
    }
    rows(job / "replayed",
         [&](const string& line) { check(completed.erase(line) == 1, "missing proof for recorded success"); });
    check(completed.empty(), "unrecorded proof");
    rows(job / "rejected", [&](const string& line) {
        const auto v = split(line);
        check(v.size() == 4 && failures.contains(v[0]) && v[3].starts_with("law " + v[2] + "("),
              "unexpected rejection");
        auto& current = ledger[line.substr(v[0].size() + 1)];
        check(current.status != "replayed", "conflicting proof outcomes");
        // A shorter timeout cannot supersede a substantive diagnostic.
        if (v[0] != "resource-limit" || current.status.empty())
            current = {v[1], v[3], v[0], "-", issuer};
    });
}

std::optional<string> shape(const string& law) {
    try {
        const auto key = review::signature(review::parse(law), true).key;
        if (!key.empty())
            return key;
    } catch (const std::runtime_error&) {
        // The small comparison grammar excludes higher-order expressions.
    }
    return {};
}
void verify_members(const Path& run, const Path& records, const Path& out) {
    std::map<string, Strings> attempts;
    std::map<string, size_t> counts;
    compressed(records / "results.tsv.gz", [&](string_view text) {
        const auto v = split(text);
        check(v.size() == 7 && (v[2] == "replayed" || failures.contains(v[2])) &&
                  (v[2] == "replayed") == (v[5] != "-") && attempts.emplace(v[0], v).second,
              "invalid trial row");
    });
    Set required;
    rows(run / "index.tsv", [&](const string& line) {
        const auto v = split(line);
        check(v.size() == 7, "bad catalog index");
        if (v[1] == "native-syntax")
            check(required.insert(v[0]).second, "duplicate native declaration");
        if (v[1] == "requires-model")
            ++counts["requires-model"];
    });
    std::map<string, Set> members;
    for (const auto& item : std::filesystem::directory_iterator(out / "proofs")) {
        const auto& dir = item.path();
        const auto id = dir.filename().string();
        check(item.is_directory() && id == digest(contents(dir / "batch.ev")), "proof digest mismatch");
        Set names;
        rows(dir / "batch.cpp", [&](const string& line) {
            check(line.starts_with("law math_Lean") && line.ends_with(';') && line.find('(') != string::npos,
                  "bad batch source");
            const auto name = line.substr(4, line.find('(') - 4);
            check(names.insert(name).second && members[id].insert(line).second, "duplicate proof member");
        });
        check(!names.empty() && contents(dir / "names") == join(names, "\n") + "\n", "incorrect proof member list");
    }
    rows(run / "laws.tsv", [&](const string& line) {
        const auto v = split(line);
        check(v.size() == 2, "bad catalog Law");
        if (!required.erase(v[0]))
            return;
        const auto it = attempts.find(v[0]);
        check(it != attempts.end(), "missing verification attempt " + v[0]);
        const auto& row = it->second;
        check(row[1] == digest(v[1]), "trial statement drift " + v[0]);
        ++counts[row[2]];
        if (row[2] == "replayed") {
            check(members.contains(row[5]) && members.at(row[5]).contains(v[1]), "wrong evidence member " + v[0]);
            ++counts[row[3]];
        }
        attempts.erase(it);
    });
    check(required.empty() && attempts.empty(), "incomplete verification coverage");
    rows(records / "totals.tsv", [&](const string& line) {
        const auto v = split(line);
        check(v.size() == 2 && counts.contains(v[0]) && number(v[1]) == counts.at(v[0]), "incorrect summary count");
        counts.erase(v[0]);
    });
    check(counts.empty(), "missing verification totals");
}
} // namespace

void general_results(const Strings& args) {
    if (args.size() == 4 && args[0] == "verify")
        return verify_members(args[1], args[2], args[3]);
    check(args.size() >= 5, "general-results RUN PROJECTED PUBLISHED OUT REPLAY...");
    const Path run = args[0], out = args[3];
    Ledger ledger;
    check(std::filesystem::create_directory(out / "proofs"), "existing proof directory");
    for (size_t i = 4; i < args.size(); ++i)
        trial(args[i], ledger, out);
    std::map<string, string> projected, published, prior;
    rows(args[1], [&](const string& line) {
        auto v = split(line);
        check(v.size() == 3 && v[0] == "lean" && projected.emplace(v[1], v[2]).second, "invalid scalar projection");
    });
    size_t total = 0, compared = 0;
    rows(args[2], [&](const string& line) {
        check(line.starts_with("law math_"), "unexpected library member");
        ++total;
        if (const auto key = shape(line)) {
            ++compared;
            published.emplace(*key, line.substr(4, line.find('(') - 4));
        }
    });
    check(total && compared, "no published comparison");
    std::cout << "compared " << compared << " of " << total << " published shapes\n";
    Set native, blocked;
    rows(run / "index.tsv", [&](const string& line) {
        auto v = split(line);
        check(v.size() == 7, "bad stage index");
        if (v[1] == "native-syntax")
            native.insert(v[0]);
        if (v[1] == "requires-model")
            blocked.insert(v[0]);
    });
    auto results = create(out / "results.tsv");
    std::map<string, size_t> counts;
    rows(run / "laws.tsv", [&](const string& line) {
        const auto v = split(line);
        check(v.size() == 2 && v[1].starts_with("law math_Lean"), "bad Law record");
        if (blocked.erase(v[0])) {
            ++counts["requires-model"];
            return;
        }
        check(native.erase(v[0]) == 1, "unexpected Law");
        const auto name = v[1].substr(4, v[1].find('(') - 4);
        const auto key = v[0] + "\t" + name + "\t" + v[1];
        const auto it = ledger.find(key);
        check(it != ledger.end(), "missing exact trial " + v[0]);
        const auto& r = it->second;
        string comparison = "unchecked", match = "-";
        if (r.status == "replayed" && projected.contains(v[0])) {
            if (const auto sig = shape(projected.at(v[0]))) {
                if (published.contains(*sig)) {
                    comparison = "published-shape";
                    match = published.at(*sig);
                } else if (prior.contains(*sig)) {
                    comparison = "draft-shape";
                    match = prior.at(*sig);
                } else {
                    comparison = "no-shape-match";
                    prior.emplace(*sig, v[0]);
                }
            }
        }
        ++counts[r.status];
        if (r.status == "replayed")
            ++counts[comparison];
        results << v[0] << '\t' << digest(r.text) << '\t' << r.status << '\t' << comparison << '\t' << match << '\t'
                << r.evidence << '\t' << r.issuer << '\n';
    });
    check(native.empty() && blocked.empty(), "missing declarations");
    results.close();
    auto summary = create(out / "totals.tsv");
    for (const auto& [key, count] : counts)
        summary << key << '\t' << count << '\n';
    summary.close();
}
} // namespace math
