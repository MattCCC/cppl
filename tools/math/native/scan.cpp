// Join each pinned declaration to at most one preselected native instance.
// Never try a second carrier after a translation or proof refusal.
#include "details.hpp"
#include "io.hpp"
#include "law.hpp"
#include "schema.hpp"

#include <cstddef>
#include <filesystem>
#include <fstream>
#include <iostream>
#include <map>
#include <optional>
#include <stdexcept>
#include <string>
#include <string_view>
#include <unordered_map>
#include <utility>
#include <vector>
namespace math {
namespace {
struct Instance {
    string id, origin, syntax, tag;
};
struct Views {
    std::unordered_map<string, Instance> table;
    std::unordered_map<string, std::pair<string, string>> history;
    void load(const Path& home, const Path& run, const Path& input) {
        auto pins = hashes(home / "environments.sha256");
        for (const auto& [file, tags] :
             std::vector<std::pair<string, Set>>{{"math-special.ir", {"GenericInt", "GenericNat"}},
                                                 {"math-nested.ir", {"NestedInt", "NestedNat"}},
                                                 {"math-logic.ir", {"LogicBool"}}}) {
            const auto bytes = contents(input / file);
            check(digest(bytes) == pins.at(file), "wrong view " + file);
            for (const auto& line : split(bytes, '\n')) {
                if (line.empty())
                    continue;
                auto f = split(line);
                check(f.size() == 7 && f[0] == "D1" && f[1] == "lean", "specialization header");
                auto tag = f[2].substr(0, f[2].find('.'));
                check(tags.contains(tag) && f[2] == tag + "." + f[6], "unmatched specialization " + f[2]);
                table.emplace(f[6], Instance{f[2], f[3], f[4], tag});
            }
        }
        rows(run / "history", [&](const string& line) {
            auto f = split(line);
            check(f.size() == 6, "history fields");
            if (f[2] == "lean")
                history.emplace(f[3], std::pair{f[0], f[1]});
        });
    }
    void apply(const Record& r, Translation& result, size_t phase, std::ofstream& log) const {
        if (r.source != "lean" || !table.contains(r.name))
            return;
        const auto& view = table.at(r.name);
        check(view.origin == r.origin, "specialization origin");
        const auto& [stage, reason] = history.at(view.id);
        auto row = [&](const string& status, const string& why, const string& node = "-") {
            log << r.key() << '\t' << view.id << '\t' << status << '\t' << why << '\t' << node << '\n';
        };
        if (stage != "decode" && stage != "translate")
            return row("prior", stage + "/" + reason);
        static const std::map<string, char> roles{{"expects", 'h'}, {"proposition", 'p'}, {"function", 'f'},
                                                  {"type", 't'},    {"instance", 'i'},    {"parameter", 'v'}};
        string metadata;
        const auto& binders = r.law.binders;
        if (view.tag == "LogicBool") {
            bool leading = true;
            for (const auto& b : binders) {
                if (leading && b.role == "proposition") {
                    metadata += 'v';
                    continue;
                }
                if (leading && b.role == "instance")
                    continue;
                leading = false;
                metadata += roles.at(b.role);
            }
        } else {
            if (binders.empty() || binders[0].role != "type")
                return row("model", "carrier");
            for (size_t j = 1; j < binders.size(); ++j)
                if (binders[j].role != "instance")
                    metadata += roles.at(binders[j].role);
        }
        Record applied{r.source, r.name, r.origin, {}, {}, {}, {}};
        auto& law = applied.law;
        try {
            law = lower(view.syntax, "lean", view.origin, metadata, "prop");
        } catch (const std::runtime_error& e) {
            if (string_view(e.what()) == "binder count")
                return row("model", "telescope");
            throw;
        }
        if (law.gaps.contains("instance") || law.gaps.contains("unsupported"))
            return row("model", "residual-instance-or-slot");
        if (view.tag == "LogicBool") {
            for (const auto& b : law.binders)
                if (b.role == "parameter" && law.raw(b.domain) != "c:Bool")
                    return row("model", "logical-domain");
        }
        auto t = schema(applied, phase);
        row(t.stage, t.reason, t.node);
        if (t.stage == "concrete") {
            t.stage = "specialization";
            t.features += ",native";
            t.levels = view.id;
            result = std::move(t);
        }
    }
};
struct Prior {
    string kind, route, start, bytes;
};
} // namespace
void scan(const Path& home, const Strings& args) {
    check(args.size() >= 3, "scan RUN DEST PHASE [INPUT]");
    const Path run = args[0], dest = args[1];
    size_t phase = number(args[2]);
    check(phase <= 5 && args.size() == (phase >= 3 ? 4U : 3U), "invalid scan arguments");
    Views views;
    if (phase >= 3)
        views.load(home, run, args[3]);
    std::unordered_map<string, Prior> queue;
    std::map<string, size_t> totals;
    rows(run / "queue.tsv", [&](const string& line) {
        auto f = split(line);
        check(f.size() == 12 && queue.emplace(f[0] + "\t" + f[1], Prior{f[2], f[3], f[10], f[11]}).second,
              "invalid queue");
    });
    check(queue.size() == 296619, "wrong corpus");
    check(std::filesystem::create_directory(dest), "existing scan");
    save(dest / "originals", std::filesystem::canonical(run).string() + "\n");
    auto diagnostics = create(dest / "diagnostics.tsv"), units = create(dest / "units.tsv"),
         schemas = create(dest / "schemas.tsv"), log = create(dest / "views.tsv");
    corpus(run, [&](const Record& r) {
        const auto key = r.key();
        const auto it = queue.find(key);
        check(it != queue.end(), "duplicate or unknown " + key);
        auto prior = std::move(it->second);
        queue.erase(it);
        const auto& law = r.law;
        auto write = [&](const Translation& t) {
            ++totals[t.stage];
            diagnostics << key << '\t' << prior.start << '\t' << prior.bytes << '\t' << prior.kind << '\t'
                        << prior.route << '\t' << t.stage << '\t' << t.reason << '\t' << t.node << '\t' << t.features
                        << '\t' << t.levels << '\n';
        };
        if (prior.route != "blocked")
            return write({"prior-" + prior.kind});
        if (law.sort == "data")
            return write({"definition"});
        if (law.gaps.contains("external"))
            return write({"external"});
        if (law.gaps.contains("unsupported") || law.gaps.contains("polymorphic"))
            return write({"decoder", "detail-required"});
        auto result = schema(r, phase);
        if (result.stage == "open")
            schemas << key << '\t' << result.text << '\n';
        if (phase >= 3 && !result.complete())
            views.apply(r, result, phase, log);
        if (result.complete()) {
            schemas << key << '\t' << result.text << '\n';
            units << key << '\t' << result.text << '\n';
        }
        write(result);
    });
    check(queue.empty(), "incomplete scan");
    diagnostics.close();
    units.close();
    schemas.close();
    log.close();
    string report;
    for (const auto& [stage, count] : totals)
        report += stage + "\t" + std::to_string(count) + "\n";
    save(dest / "counts.tsv", report);
    std::cout << report;
}
} // namespace math
