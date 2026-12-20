// Check proof and definition side tables. No accepted C++L proof statuses
// are produced, including when a native proof has no flagged dependencies.
#include "details.hpp"
#include "io.hpp"
#include "law.hpp"

#include <algorithm>
#include <cstddef>
#include <fstream>
#include <iostream>
#include <map>
#include <set>
#include <string>
#include <string_view>
#include <unordered_map>
#include <utility>
#include <vector>
namespace math {
namespace {
struct Term {
    Strings fields;
    std::vector<size_t> children;
    const string& op() const {
        return fields.at(0);
    }
};
using Dag = std::vector<Term>;
Dag parse_dag(string_view text) {
    Dag nodes;
    for (const auto& part : split(text, ' ')) {
        auto n = split(part, ',');
        const auto& op = n.at(0);
        const size_t count = op == "p" || op == "l" || op == "a" ? 2 : op == "d" ? 3 : op == "r" ? 1 : 0;
        check(count || (op.size() == 1 && string_view("cvnsu").find(op) != string_view::npos), "unknown term opcode");
        const auto size = op == "l" || op == "p" ? 5U : op == "d" ? 6U : op == "r" ? 4U : op == "a" ? 3U : 2U;
        check(op == "c" ? n.size() >= 2 : n.size() == size, "term shape");
        std::vector<size_t> edges;
        for (size_t j = n.size() - count; j < n.size(); ++j) {
            const auto v = number(n[j]);
            check(v < nodes.size(), "cyclic or missing child");
            edges.push_back(v);
        }
        n.resize(n.size() - count);
        nodes.push_back({std::move(n), std::move(edges)});
    }
    return nodes;
}
bool same(const Dag& nodes, size_t root, const string& original) {
    Set deps;
    std::vector<bool> seen(nodes.size());
    std::vector<size_t> stack{root};
    while (!stack.empty()) {
        const auto i = stack.back();
        stack.pop_back();
        if (seen.at(i))
            continue;
        seen[i] = true;
        const auto& n = nodes.at(i);
        if (n.op() == "c")
            deps.insert(n.fields.at(1));
        stack.insert(stack.end(), n.children.begin(), n.children.end());
    }
    const auto items = original == "-" ? Strings{} : split(original, ',');
    return items.size() == deps.size() &&
           std::all_of(items.begin(), items.end(), [&](const string& name) { return deps.contains(name); });
}
bool matches(const Dag& nodes, size_t root, const string& syntax) {
    // Consume the exact D1 application spine. Metadata can separate two
    // adjacent spines in D1 even when it is omitted by T1.
    const auto expected = split(syntax, ' ');
    std::vector<size_t> stack{root};
    static const std::map<string, string> modes{{"e", "p"}, {"i", "h"}, {"s", "s"}, {"j", "j"}};
    for (const auto& token : expected) {
        if (stack.empty())
            return false;
        size_t i = stack.back();
        stack.pop_back();
        const auto& n = nodes.at(i);
        auto& f = n.fields;
        auto& op = f[0];
        if (op == "a") {
            if (!token.starts_with("a:"))
                return false;
            auto count = number(token.substr(2));
            if (!count || count > expected.size())
                return false;
            for (size_t j = 0; j < count; ++j) {
                if (nodes.at(i).op() != "a")
                    return false;
                stack.push_back(nodes[i].children[1]);
                i = nodes[i].children[0];
            }
            stack.push_back(i);
            continue;
        }
        string atom;
        if (op == "c") {
            atom = "c:" + f.at(1);
            if (f.size() > 2)
                atom += "@[" + join(Strings(f.begin() + 2, f.end()), "%2C%20") + "]";
        } else if (op == "p")
            atom = modes.at(f.at(1)) + ":" + f.at(2);
        else if (op == "l")
            atom = "l:" + f.at(2);
        else if (op == "r")
            atom = "r:" + f.at(1) + ":" + f.at(2);
        else if (op == "s")
            atom = "unsupported";
        else
            atom = op + ":" + f.at(1);
        if (atom != token)
            return false;
        stack.insert(stack.end(), n.children.rbegin(), n.children.rend());
    }
    return stack.empty();
}
void lean(const Path& input, const Path& archive, std::ofstream& summary) {
    struct Entry {
        std::vector<Entry*> parents;
        unsigned mask{};
        bool defined{};
    };
    std::unordered_map<string, Entry> graph;
    const std::map<string, unsigned> flags{
        {"propext", 1},       {"Classical.choice", 2},          {"Quot.sound", 4}, {"funext", 8}, {"Set.ext", 16},
        {"Classical.em", 32}, {"Classical.byContradiction", 32}};
    Strings roots;
    std::ifstream original(input / "math-public.ir");
    Strings expected;
    auto advance = [&] {
        string row;
        if (std::getline(original, row)) {
            expected = split(row);
            check(expected.size() == 7 && expected[0] == "D1" && expected[1] == "lean", "Lean D1 header");
        } else {
            check(original.eof() && !original.bad(), "D1 read");
            expected.clear();
        }
    };
    advance();
    compressed(archive / "lean.t1.gz", [&](string_view row) {
        auto parts = split(row);
        check(parts.size() == 9 && parts[0] == "T1" && parts[1] == "lean", "lean header");
        const auto& name = parts[2];
        const auto dag = parse_dag(parts[8]);
        const auto ty = number(parts[6]);
        check(ty < dag.size() && (parts[7] == "-" || number(parts[7]) < dag.size()), "bad roots " + name);
        if (!expected.empty() && name == expected[2]) {
            check(parts[4] == "theorem" && parts[7] != "-" && parts[3] == expected[3], "origin/body " + name);
            check(matches(dag, ty, expected[4]), "type " + name);
            check(same(dag, ty, expected[5]) && same(dag, number(parts[7]), expected[6]), "dependencies " + name);
            roots.push_back(name);
            advance();
        }
        auto& entry = graph[name];
        check(!entry.defined, "duplicate " + name);
        entry.defined = true;
        if (flags.contains(name))
            entry.mask = flags.at(name);
        if (parts[4] == "axiom")
            check(entry.mask == 1 || entry.mask == 2 || entry.mask == 4, "unexpected axiom " + name);
        Set deps;
        for (const auto& n : dag)
            if (n.op() == "c")
                deps.insert(n.fields.at(1));
        for (auto& d : deps)
            graph[d].parents.push_back(&entry);
    });
    check(expected.empty() && roots.size() == 279034 && graph.size() == 500184, "incomplete Lean closure");
    std::vector<Entry*> queue;
    for (auto& [key, entry] : graph) {
        check(entry.defined, "missing dependency " + key);
        if (entry.mask)
            queue.push_back(&entry);
    }
    while (!queue.empty()) {
        auto* n = queue.back();
        queue.pop_back();
        for (auto* parent : n->parents) {
            if ((parent->mask | n->mask) == parent->mask)
                continue;
            parent->mask |= n->mask;
            queue.push_back(parent);
        }
    }
    for (const auto& key : roots)
        summary << "lean\t" << key << "\tbody\t" << graph.at(key).mask << '\n';
    std::cout << roots.size() << " theorem roots, " << graph.size() << " closure records\n";
}
void rocq(const Path& input, const Path& archive, std::ofstream& summary) {
    std::ifstream original(input / "math-boot.ir"), standard(input / "math-rocq.ir");
    size_t count = 0, available = 0;
    compressed(archive / "rocq.t1.gz", [&](string_view row) {
        auto f = split(row);
        check(f.size() == 9 && f[0] == "T1" && f[1] == "rocq", "Rocq header");
        const auto d1 = "D1\t" + join(Strings(f.begin() + 1, f.begin() + 7), "\t");
        bool stdlib = f[2].starts_with("Stdlib.");
        string expected;
        check(bool(std::getline(original, expected)) && expected == d1, "wrong D1 " + f[2]);
        if (stdlib)
            check(bool(std::getline(standard, expected)) && expected == d1, "stdlib D1 " + f[2]);
        if (f[7] != "-") {
            (void)bind_details(f[7], f[8]);
            ++available;
        }
        ++count;
        summary << (stdlib ? "stdlib" : "mathcomp") << '\t' << f[2] << '\t' << (f[7] == "-" ? "unavailable" : "body")
                << "\tunknown\n";
    });
    check(original.peek() == std::char_traits<char>::eof() && standard.peek() == std::char_traits<char>::eof() &&
              !original.bad() && !standard.bad() && count == 17585 && available == 17535,
          "incomplete Rocq input");
    std::cout << count << " Rocq and MathComp records, " << available << " available bodies\n";
}
} // namespace
void terms(const Strings& args) {
    check(args.size() == 3, "terms INPUT ARCHIVE OUTPUT");
    auto summary = create(args[2]);
    rocq(args[0], args[1], summary);
    lean(args[0], args[1], summary);
    summary.close();
}
} // namespace math
