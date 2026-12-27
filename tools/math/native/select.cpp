// Read only selected indexed members. Check their digest and their exact
// key and D1 size before materializing any files for downstream consumption.
#include "cppl/json/json.hpp"
#include "details.hpp"
#include "io.hpp"
#include "law.hpp"

#include <algorithm>
#include <cstddef>
#include <filesystem>
#include <iostream>
#include <map>
#include <stdexcept>
#include <string>
#include <string_view>
#include <utility>
#include <vector>
namespace math {
void take(const Path& home, const Strings& args) {
    check(args.size() >= 2, "take RUN NEW_DIRECTORY [key=value ...]");
    Path run = args[0], dest = args[1];
    Fields filters;
    const Set options{"source", "name",   "prefix", "kind",  "route",  "old",    "reason",
                      "op",     "symbol", "module", "limit", "offset", "against"};
    for (size_t j = 2; j < args.size(); ++j) {
        auto pos = args[j].find('=');
        auto key = args[j].substr(0, pos);
        check(pos != string::npos && pos + 1 < args[j].size() && options.contains(key) &&
                  filters.emplace(key, args[j].substr(pos + 1)).second,
              "invalid filter");
    }
    const size_t limit = filters.contains("limit") ? number(filters.at("limit")) : 128;
    const size_t offset = filters.contains("offset") ? number(filters.at("offset")) : 0;
    check(limit >= 1 && limit <= 4096 && offset <= 999999, "selection bounds");
    auto matches = [&](const string& k, const string& v) {
        return !filters.contains(k) || v == filters.at(k);
    };
    auto pins = hashes(run / "content.sha256");
    for (auto& [path, sha] : hashes(run / "shards.sha256"))
        check(pins.emplace(path, sha).second, "duplicate pin");
    auto checked = [&](const string& file) {
        auto blob = contents(run / file);
        check(digest(blob) == pins.at(file), "stale " + file);
        return blob;
    };
    Fields targets, wanted;
    Set previous;
    for (const auto& row : split(checked("targets.tsv"), '\n')) {
        if (row.empty())
            continue;
        auto f = split(row);
        check(f.size() == 3 && targets.emplace(f[0] + "\t" + f[1], f[2]).second, "invalid target");
    }
    if (filters.contains("against"))
        rows(filters.at("against"), [&](const string& line) {
            auto f = split(line);
            check(f.size() == 3 && f[2].starts_with("law math_"), "comparison TSV");
            previous.insert(f[2]);
        });
    for (const auto& row : split(checked("queue.tsv"), '\n')) {
        if (row.empty())
            continue;
        auto f = split(row);
        check(f.size() == 12, "queue");
        if (!matches("source", f[0]) || !matches("name", f[1]) || !matches("kind", f[2]) || !matches("route", f[3]) ||
            !matches("op", f[7]) || !matches("reason", f[4]) || !matches("old", f[5]) ||
            (filters.contains("prefix") && !f[1].starts_with(filters.at("prefix"))))
            continue;
        const auto key = f[0] + "\t" + f[1];
        if (!targets.contains(key) || !previous.contains(targets.at(key)))
            check(wanted.emplace(key, row).second, "duplicate source key");
    }
    Fields extras;
    bool enriched = std::filesystem::exists(run / "details");
    if (enriched)
        extras = metadata(home, run / "details");
    Fields output;
    for (const auto* name : {"queue", "surface", "records", "templates", "candidates", "original"})
        output[name] = "";
    size_t selected = 0, skipped = 0, candidates = 0;
    for (auto& line : split(checked("dag/shards"), '\n')) {
        if (line.empty() || selected == limit)
            break;
        const auto shard = split(line).at(0);
        const auto parts = split(shard, '-');
        check(parts.size() == 2 && Set{"lean", "mathcomp", "stdlib"}.contains(parts[0]) && parts[1].size() == 2 &&
                  parts[1].find_first_not_of("0123456789") == string::npos,
              "shard name");
        if (!matches("source", parts[0]))
            continue;
        const auto path = "dag/" + shard;
        auto index = split(checked(path + ".tsv"), '\n');
        check(!index.empty() && index.back().empty(), "truncated index");
        index.pop_back();
        const auto end = number(split(checked(path + ".end"), '\n').at(0));
        string buf, last;
        Strings block;
        for (size_t j = 0; j < index.size() && selected < limit; ++j) {
            const auto f = split(index[j]);
            check(f.size() == 14, "shard fields");
            auto key = f[0] + "\t" + f[1];
            if (!wanted.contains(key) || !matches("module", f[9]))
                continue;
            const auto symbols = split(f[13], ',');
            if (filters.contains("symbol") &&
                std::find(symbols.begin(), symbols.end(), filters.at("symbol")) == symbols.end())
                continue;
            if (skipped++ < offset)
                continue;
            const size_t pos = number(f[5]);
            check(pos == j % 128, "member index");
            if (f[4] != last) {
                if (buf.empty()) {
                    buf = checked(path + ".gz");
                    check(buf.size() == end, "file size");
                }
                size_t next = j - pos + 128, start = number(f[4]);
                size_t stop = next < index.size() ? number(split(index[next]).at(4)) : end;
                check(start < stop && stop <= end, "member boundaries");
                block = split(inflate_member(string_view(buf).substr(start, stop - start)), '\n');
                check(block.back().empty(), "truncated JSON member");
                last = f[4];
            }
            const auto& raw = block.at(pos);
            auto record = parse_record(raw);
            check(record.key() == key, "mismatched index");
            const auto& queue = wanted.at(key);
            output["queue"] += queue + "\n";
            auto d1 = record.original();
            check(d1.size() + 1 == number(f[3]), "wrong record size");
            output["original"] += d1 + '\n';
            const auto& gaps = record.law.gaps;
            if (enriched && (gaps.contains("unsupported") || gaps.contains("sort") || gaps.contains("polymorphic"))) {
                auto obj = cppl::json::parse(raw);
                obj.set("extra", bind_details(record.law.syntax(), extras.at(key)));
                output["records"] += obj.dump() + '\n';
            } else
                output["records"] += raw + '\n';
            if (!record.draft.text.empty()) {
                output["templates"] += key + "\t" + display(record) + "\n";
                output["surface"] += key + "\t" + surface(record) + "\n";
            }
            if (split(queue).at(2) == "unverified") {
                output["candidates"] += key + "\t" + targets.at(key) + "\n";
                ++candidates;
            }
            ++selected;
        }
    }
    check(selected > 0, "no matching records");
    check(std::filesystem::create_directory(dest), "existing selection");
    for (const auto& [name, bytes] : output)
        save(dest / name, bytes);
    std::cout << selected << " selected, " << candidates << " distinct unverified candidates\n";
}

namespace {
bool proof_reference(const Law& law) {
    struct Scope {
        size_t id, depth, outer;
    };
    std::vector<Scope> work;
    bool proof = false;
    for (size_t j = 0; j < law.binders.size(); ++j) {
        proof |= law.binders[j].role == "expects";
        work.push_back({law.binders[j].domain, j, j});
    }
    if (!proof)
        return false;
    work.push_back({law.result, law.binders.size(), law.binders.size()});
    while (!work.empty()) {
        auto [i, depth, outer] = work.back();
        work.pop_back();
        auto& n = law[i];
        if (n.kind == "ref") {
            check(n.index() < depth, "scope");
            auto j = depth - n.index() - 1;
            if (j < outer && law.binders[j].role == "expects")
                return true;
        }
        for (size_t j = 0; j < n.args.size(); ++j)
            work.push_back({n[j], depth + (n.binds() && j + 1 == n.args.size()), outer});
    }
    return false;
}
} // namespace
void profile(const Strings& args) {
    check(args.size() == 1 || args.size() == 2, "profile RUN [REFERENCES]");
    std::map<string, size_t> totals;
    size_t props = 0, data = 0, hypotheses = 0;
    string refs;
    corpus(args[0], [&](const Record& r) {
        const auto& law = r.law;
        if (law.sort == "data") {
            ++data;
            return;
        }
        ++props;
        Set flags;
        for (const auto& b : law.binders) {
            flags.insert(b.role);
            hypotheses += b.role == "expects";
        }
        if (law.gaps.contains("unsupported"))
            flags.insert("opaque-scope");
        else if (proof_reference(law)) {
            flags.insert("proof-reference");
            refs += r.key() + '\n';
        }
        for (const auto& n : law.nodes) {
            if (n.kind == "lambda" || n.kind == "sort")
                flags.insert(n.kind);
            if (n.kind == "apply") {
                if (law[n[0]].kind == "ref")
                    flags.insert("applied-variable");
                if (n.tag == "iff" || n.tag == "exists")
                    flags.insert(n.tag);
            }
        }
        for (const auto& key : flags)
            ++totals[key];
    });
    check(props == 290827 && data == 5792, "incomplete profile");
    if (args.size() > 1)
        save(args[1], refs);
    std::cout << "propositions\t" << props << "\ndata\t" << data << "\nhypotheses\t" << hypotheses << '\n';
    for (auto& [key, count] : totals)
        std::cout << key << '\t' << count << '\n';
}

void test(const Strings& args) {
    check(args.size() == 1, "check SLICE");
    const Path dir = args[0];
    const auto fields = split(split(contents(dir / "original"), '\n').at(0));
    check(fields.size() == 7 && fields[0] == "D1" && fields[2] == "Nat.add_le_add", "expected Nat.add_le_add");
    const auto& ty = fields[4];
    auto original = [&](const string& syntax, const string& roles = "vvvvhh") {
        return lower(syntax, fields[1], fields[3], roles, "prop");
    };
    Record r{fields[1], fields[2], fields[3], fields[5], fields[6], original(ty), {}};
    r.draft = emit(r);
    check(r.draft.missing.empty() && r.key() + "\t" + r.draft.text + "\n" == contents(dir / "candidates"), "draft");
    check(r.key() + "\t" + surface(r) + "\n" == contents(dir / "surface"), "surface");
    check(parse_record(r.serialize()).original() == r.original(), "D1 round trip");
    for (size_t i = 0; i < 6; ++i)
        check(r.law.binders.at(i).role == (i < 4 ? "parameter" : "expects"), "role");
    auto rejected = [](auto fn, string_view message) {
        try {
            fn();
        } catch (const std::runtime_error& error) {
            check(string_view(error.what()).find(message) != string_view::npos, "wrong refusal");
            return;
        }
        throw std::runtime_error("accepted mutation");
    };
    auto changed = [&](const string& from, const string& to) {
        string copy = ty;
        copy.replace(copy.find(from), from.size(), to);
        return copy;
    };
    rejected([&] { original(ty + " c:True"); }, "trailing");
    rejected([&] { original(changed("v:", "v:12345")); }, "dangling");
    rejected([&] { original(changed("a:4", "a:4000")); }, "short");
    rejected([&] { original(changed("a:4", "a:-1")); }, "invalid");
    rejected([&] { original(ty, "vvvh"); }, "binder count");
    rejected([&] { original(ty, "vvvvh?"); }, "roles");
    for (const auto& [a, b] : std::vector<std::pair<string, string>>{{"c:instAddNat", "c:Int.instAdd"},
                                                                     {"c:instLENat", "c:Int.instLEInt"},
                                                                     {"c:HAdd.hAdd", "c:HDiv.hDiv"},
                                                                     {"c:HAdd.hAdd", "c:HSub.hSub"},
                                                                     {"c:LE.le", "c:LT.lt"}}) {
        r.law = original(changed(a, b));
        r.draft = emit(r);
        Set deps;
        (void)display(r, &deps);
        check(!r.draft.missing.empty() && !deps.empty(), "unblocked instance mutation");
    }
    r.law = lower("p:x c:Nat d:t c:Nat v:0 l:x c:Nat v:2", r.source, r.origin, "v", "data");
    rejected([&] { surface(r); }, "not a proposition");
    rejected([&] { original("x:unsupported:3 c:Nat"); }, "short");
    r.law = lower("x:unsupported:1 v:3", "stdlib", "opaque", "", "prop");
    check(r.law.gaps.contains("opaque-scope") && !emit(r).missing.empty(), "opaque scope");
    std::cout << "Declaration mapping and refusal checks passed\n";
}
} // namespace math
