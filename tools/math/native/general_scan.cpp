// SPEC: SCHEMA-041..048. Offline grammar pass. No proof evidence, checked
// theorem or imported assumption is accepted or produced by this command.
#include "commands.hpp"
#include "general.hpp"
#include "io.hpp"
#include "law.hpp"
#include "math_schema.hpp"

#include <cstddef>
#include <filesystem>
#include <fstream>
#include <iostream>
#include <map>
#include <string>
#include <string_view>
#include <utility>
#include <vector>

namespace math {
namespace {
namespace syntax = cppl::driver::math;
using general::Gap;
using general::Symbols;
using std::to_string;
Strings levels(const string& s) {
    return s == "-" ? Strings{} : split(s, ',');
}
struct Input {
    std::map<string, string> parameters, roles, products;
    Symbols symbols;
    Set published, selection;
    bool partial{};
    Input(const Path& home, const Strings& args) {
        rows(args[2], [&](const auto& line) {
            auto f = split(line);
            if (f[0] == "T") {
                check(f.size() == 3 && parameters.emplace(f[1], f[2]).second, "invalid level manifest");
                return;
            }
            check(f[0] == "S" && f.size() == 8 && !f[6].empty() && !f[7].empty(), "invalid symbol signature");
            general::Symbol symbol{levels(f[2]).size(), f[3], f[4], f[5]};
            check(symbols.emplace(f[1], std::move(symbol)).second, "duplicate symbol " + f[1]);
        });
        rows(args[1], [&](const auto& line) {
            auto f = split(line);
            check(f.size() == 2 && parameters.contains(f[0]) && roles.emplace(f[0], f[1]).second,
                  "invalid theorem roles");
        });
        check(parameters.size() == 279034 && roles.size() == parameters.size() && !symbols.empty(), "incomplete input");
        rows(home / "library.ir", [&](const auto& line) {
            auto f = split(line);
            check(f.size() == 7 && f[0] == "D1", "library row");
            if (f[1] == "lean")
                published.insert(f[2]);
        });
        rows(args[3], [&](const auto& line) {
            auto f = split(line);
            check(f.size() == 2 && parameters.contains(f[0]) && products.emplace(f[0], f[1] == "-" ? "" : f[1]).second,
                  "invalid product index");
        });
        check(products.size() == parameters.size(), "incomplete product index");
        if (args.size() == 6) {
            partial = true;
            rows(args[5], [&](const auto& id) {
                check(parameters.contains(id) && selection.insert(id).second, "invalid selection " + id);
            });
            check(!selection.empty(), "empty selection");
        }
    }
};
struct Writer {
    std::ofstream index, accepted, links, binders, blocks, sources;
    std::map<string, size_t> totals, gaps, frequencies, last, blockers;
    std::map<string, string> seen;
    size_t cursor{};
    explicit Writer(const Path& out)
        : index(create(out / "index.tsv")),
          accepted(create(out / "laws.tsv")),
          links(create(out / "references.tsv")),
          binders(create(out / "binders.tsv")),
          blocks(create(out / "blocked.tsv")),
          sources(create(out / "sources.tsv")) {}
    void record(const string& id, const string& stage, const string& reason = "-", const string& node = "-",
                size_t length = 0, const string& features = "-") {
        ++totals[stage];
        index << id << '\t' << stage << '\t' << reason << '\t' << node << '\t' << cursor << '\t' << length << '\t'
              << features << '\n';
        cursor += length;
    }
    void visit(const Strings& row, const string& metadata, const Input& input, size_t start, size_t bytes) {
        const auto& id = row[2];
        sources << id << '\t' << row[3] << '\t' << start << '\t' << bytes << '\n';
        if (input.published.contains(id))
            return record(id, "published-source");
        auto law = lower(row[4], "lean", row[3], metadata == "-" ? "" : metadata, "prop");
        try {
            auto target =
                general::translate(law, levels(input.parameters.at(id)), input.symbols, input.products.at(id));
            const auto encoded = general::identifier(id);
            // A leading escape must not introduce a reserved double
            // underscore. Separate it from the ordinary name space.
            auto name = (encoded.starts_with('_') ? "math_LeanEsc" : "math_Lean_") + encoded;
            if (name.size() > 256)
                throw Gap{"identifier-limit", law.root};
            auto text = "law " + name + target.statement;
            const auto unit = syntax::parse(text);
            check(unit.parts.size() == 1 && unit[0].form == syntax::Form::Schema && unit[0].text == name,
                  "unexpected declaration " + id);
            auto [prev, added] = seen.emplace(target.statement, id);
            if (!added)
                return record(id, "alias", prev->second);
            Set used;
            for (const auto& [alias, ref] : target.dependencies) {
                links << id << '\t' << alias << '\t' << ref.token << '\t' << ref.kind << '\n';
                used.insert(bare(ref.token).substr(2));
            }
            for (const auto& sym : used)
                ++frequencies[sym];
            if (used.size() == 1)
                ++last[*used.begin()];
            binders << id << '\t' << input.parameters.at(id) << '\t' << metadata << '\t' << csv(target.telescope)
                    << '\n';
            auto line = id + "\t" + text + "\n";
            accepted << line;
            record(id, used.empty() ? "native-syntax" : "requires-model", to_string(used.size()), "-", line.size(),
                   csv(target.features));
        } catch (const Gap& gap) {
            ++gaps[gap.reason];
            const auto& node = law[gap.node];
            const auto& head = node.kind == "apply" ? law[node[0]] : node;
            const auto key = head.kind == "symbol" ? bare(head.token).substr(2) : "-";
            blocks << id << '\t' << gap.reason << '\t' << key << '\t' << gap.node << '\n';
            if (key != "-")
                ++blockers[key];
            const bool trivial =
                gap.reason == "reflexive" || gap.reason == "premise-copy" || gap.reason == "empty-domain";
            record(id, trivial ? "excluded" : "unsupported", gap.reason, to_string(gap.node));
        } catch (const syntax::Error& e) {
            ++gaps[e.what()];
            record(id, "grammar", e.what());
        }
    }
    void close(const Path& out, const Symbols& symbols) {
        index.close();
        accepted.close();
        links.close();
        binders.close();
        blocks.close();
        sources.close();
        auto counts = create(out / "counts.tsv"), causes = create(out / "gaps.tsv"),
             deps = create(out / "dependencies.tsv");
        for (const auto& [k, v] : totals) {
            counts << k << '\t' << v << '\n';
            std::cout << k << '\t' << v << '\n';
        }
        for (const auto& [k, v] : gaps)
            causes << k << '\t' << v << '\n';
        for (const auto& [k, info] : symbols) {
            if (!frequencies.contains(k) && !blockers.contains(k))
                continue;
            deps << k << '\t' << frequencies[k] << '\t' << last[k] << '\t' << blockers[k] << '\t' << info.category
                 << '\t' << info.module << '\n';
        }
        counts.close();
        causes.close();
        deps.close();
    }
};
} // namespace
void general_scan(const Path& home, const Strings& args) {
    check(args.size() == 5 || args.size() == 6, "general D1 ROLES SIGNATURES PRODUCTS OUTPUT [IDS]");
    Input input(home, args);
    const Path out = args[4];
    check(std::filesystem::create_directory(out), "existing output");
    Writer writer(out);
    size_t cursor = 0;
    rows(args[0], [&](const string& line) {
        auto row = split(line);
        check(row.size() == 7 && row[0] == "D1" && row[1] == "lean", "unexpected declaration source");
        auto role = input.roles.find(row[2]);
        check(role != input.roles.end(), "missing manifest or repeated declaration " + row[2]);
        if (!input.partial || input.selection.erase(row[2]))
            writer.visit(row, role->second, input, cursor, line.size() + 1);
        cursor += line.size() + 1;
        input.roles.erase(role);
    });
    check(input.roles.empty() && input.selection.empty(), "incomplete declaration pass");
    writer.close(out, input.symbols);
}
} // namespace math
