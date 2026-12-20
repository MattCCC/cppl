// SPEC: SCHEMA-041, SCHEMA-043, SCHEMA-046. Source-side triage only.
// The syntax at the root of a Lean proof does not identify a C++L rule.
#include "commands.hpp"
#include "io.hpp"

#include <cstddef>
#include <filesystem>
#include <fstream>
#include <ios>
#include <map>
#include <string>
#include <string_view>
#include <vector>

namespace math {
namespace {
// T1 is a postorder DAG. Look through leading lambdas and the function
// side of applications without reducing, rewriting or discarding a term.
string root_kind(const Strings& row) {
    if (row[7] == "-")
        return "unavailable";
    std::vector<string_view> nodes;
    const string_view data(row[8]);
    size_t pos = 0;
    for (;;) {
        const auto end = data.find(' ', pos);
        nodes.push_back(data.substr(pos, end - pos));
        if (end == string_view::npos)
            break;
        pos = end + 1;
    }
    auto i = number(row[7]);
    check(i < nodes.size(), "invalid proof root");
    bool spine = false;
    for (;;) {
        const auto node = split(nodes[i], ',');
        if (node[0] == "c") {
            check(node.size() >= 2 && !node[1].empty(), "invalid proof constant");
            return "constant:" + node[1];
        }
        if (node[0] == "v")
            return "variable";
        if (node[0] == "d")
            return "let";
        if (node[0] == "r")
            return "projection";
        if (node[0] == "l" && spine)
            return "applied-lambda";
        if (node[0] != "l" && node[0] != "a")
            return "other:" + node[0];
        spine = spine || node[0] == "a";
        check(node.size() == (spine ? 3U : 5U), "invalid proof spine");
        const auto child = number(node[spine ? 1 : 4]);
        check(child < i, "non-postorder proof edge");
        i = child;
    }
}
void index_pages(const Path& dir) {
    std::map<string, string> flags;
    rows(dir / "terms.tsv", [&](const string& line) {
        const auto f = split(line);
        check(f.size() == 4, "invalid term audit");
        if (f[0] == "lean")
            check(f[2] == "body" && number(f[3]) < 64 && flags.emplace(f[1], f[3]).second, "invalid Lean term audit");
    });
    check(flags.size() == 279034, "incomplete Lean audit");
    size_t offset = 0;
    Set names;
    auto out = create(dir / "pages.tsv");
    rows(dir / "lean.t1", [&](const string& line) {
        auto row = split(line);
        check(row.size() == 9 && row[0] == "T1" && row[1] == "lean" && names.insert(row[2]).second, "invalid T1 row");
        auto match = flags.find(row[2]);
        string head = "-", mask = "-";
        if (match != flags.end()) {
            check(row[4] == "theorem" && row[7] != "-", "missing public proof");
            head = root_kind(row);
            mask = match->second;
            flags.erase(match);
        }
        out << row[2] << '\t' << row[3] << '\t' << row[4] << '\t' << offset << '\t' << line.size() + 1 << '\t'
            << digest(line) << '\t' << head << '\t' << mask << '\n';
        offset += line.size() + 1;
    });
    check(offset == std::filesystem::file_size(dir / "lean.t1") && flags.empty() && names.size() == 500184,
          "incomplete T1");
    out.close();
}
void take_pages(const Path& dir, const Path& ids, const Path& dest) {
    Strings order;
    std::map<string, string> selected;
    rows(ids, [&](const string& s) {
        check(!s.empty() && s.find('\t') == string::npos && selected.try_emplace(s).second, "invalid selection");
        order.push_back(s);
    });
    check(!selected.empty(), "empty selection");
    // The pinned T1 archive and the declaration catalogue have different orders.
    rows(dir / "pages.tsv", [&](const string& line) {
        const auto it = selected.find(line.substr(0, line.find('\t')));
        if (it != selected.end())
            it->second = line;
    });
    std::ifstream source(dir / "lean.t1", std::ios::binary);
    check(bool(source), "missing Lean terms");
    check(std::filesystem::create_directory(dest), "existing page output");
    auto terms = create(dest / "selected.t1"), summary = create(dest / "selected.tsv");
    for (const auto& name : order) {
        const auto& line = selected.at(name);
        check(!line.empty(), "unknown theorem selection " + name);
        const auto f = split(line);
        check(f.size() == 8 && f[7] != "-" && f[2] == "theorem", "not a public theorem " + name);
        const auto offset = number(f[3]), bytes = number(f[4]);
        check(bytes > 1 && bytes <= 268435456, "oversized T1 page");
        source.seekg(static_cast<std::streamoff>(offset));
        string page(bytes, '\0');
        check(bool(source.read(page.data(), static_cast<std::streamsize>(bytes))) && page.back() == '\n',
              "missing T1 page " + name);
        page.pop_back();
        check(digest(page) == f[5] && page.starts_with("T1\tlean\t" + name + "\t" + f[1] + "\ttheorem\t"),
              "wrong T1 page " + name);
        terms << page << '\n';
        summary << line << '\n';
    }
    terms.close();
    summary.close();
}
} // namespace
void proof_pages(const Strings& args) {
    if (args.size() == 2 && args[0] == "index")
        return index_pages(args[1]);
    if (args.size() == 4 && args[0] == "take")
        return take_pages(args[1], args[2], args[3]);
    check(false, "proof-pages index DIR | take DIR IDS OUT");
}
} // namespace math
