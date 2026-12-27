// Local postorder indices preserve every D1 occurrence when expanded.
// Operation tags describe the source and never authorize a translation.
#include "law.hpp"

#include "cppl/json/json.hpp"
#include "io.hpp"

#include <cmath>
#include <cstddef>
#include <cstdint>
#include <functional>
#include <map>
#include <string>
#include <string_view>
#include <unordered_map>
#include <utility>
#include <vector>
namespace math {
namespace json = cppl::json;
using std::to_string;
string bare(const string& token) {
    return token.substr(0, token.rfind("@["));
}
bool Node::product() const {
    return kind == "explicit" || kind == "implicit" || kind == "strict" || kind == "instance";
}
namespace {
const auto tags = [] {
    std::unordered_map<string, string> m{{"Eq", "eq"},
                                         {"Corelib.Init.Logic.eq:0", "eq"},
                                         {"Ne", "ne"},
                                         {"Corelib.Init.Logic.not_eq", "ne"},
                                         {"And", "and"},
                                         {"Corelib.Init.Logic.and:0", "and"},
                                         {"Or", "or"},
                                         {"Corelib.Init.Logic.or:0", "or"},
                                         {"Not", "not"},
                                         {"Corelib.Init.Logic.not", "not"},
                                         {"Iff", "iff"},
                                         {"Corelib.Init.Logic.iff", "iff"},
                                         {"Exists", "exists"},
                                         {"Corelib.Init.Logic.ex:0", "exists"},
                                         {"ite", "conditional"},
                                         {"dite", "conditional"},
                                         {"LT.lt", "lt"},
                                         {"Corelib.Init.Peano.lt", "lt"},
                                         {"LE.le", "le"},
                                         {"Corelib.Init.Peano.le:0", "le"},
                                         {"GT.gt", "gt"},
                                         {"GE.ge", "ge"},
                                         {"Membership.mem", "membership"},
                                         {"HasSubset.Subset", "subset"},
                                         {"HAdd.hAdd", "add"},
                                         {"Nat.add", "add"},
                                         {"Int.add", "add"},
                                         {"mathcomp.boot.ssrnat.addn", "add"},
                                         {"HSub.hSub", "sub"},
                                         {"Nat.sub", "sub"},
                                         {"Int.sub", "sub"},
                                         {"mathcomp.boot.ssrnat.subn", "sub"},
                                         {"HMul.hMul", "mul"},
                                         {"Nat.mul", "mul"},
                                         {"Int.mul", "mul"},
                                         {"mathcomp.boot.ssrnat.muln", "mul"},
                                         {"HDiv.hDiv", "div"},
                                         {"Nat.div", "div"},
                                         {"Int.ediv", "div"},
                                         {"HMod.hMod", "mod"},
                                         {"Nat.mod", "mod"},
                                         {"Int.emod", "mod"},
                                         {"Int.tdiv", "tdiv"},
                                         {"Int.tmod", "tmod"},
                                         {"HPow.hPow", "pow"},
                                         {"Neg.neg", "neg"},
                                         {"HAnd.hAnd", "bitAnd"},
                                         {"HOr.hOr", "bitOr"},
                                         {"HXor.hXor", "xor"},
                                         {"Complement.complement", "complement"},
                                         {"Nat.cast", "cast"},
                                         {"Int.cast", "cast"},
                                         {"OfNat.ofNat", "numeral"},
                                         {"List.length", "length"},
                                         {"Array.size", "length"},
                                         {"HAppend.hAppend", "concat"},
                                         {"List.append", "concat"},
                                         {"GetElem.getElem", "index"},
                                         {"List.reverse", "reverse"},
                                         {"Union.union", "union"},
                                         {"Inter.inter", "inter"},
                                         {"Finset.sum", "sum"},
                                         {"Finset.prod", "product"},
                                         {"List.Perm", "permutation"},
                                         {"List.Sorted", "sorted"},
                                         {"WellFounded", "wellFounded"},
                                         {"Nat", "natural"},
                                         {"Corelib.Init.Datatypes.nat:0", "natural"},
                                         {"Int", "integer"},
                                         {"Corelib.Numbers.BinNums.Z:0", "integer"},
                                         {"Bool", "boolean"},
                                         {"Corelib.Init.Datatypes.bool:0", "boolean"},
                                         {"Prop", "predicate"},
                                         {"List", "list"},
                                         {"Corelib.Init.Datatypes.list:0", "list"},
                                         {"Set", "set"},
                                         {"Finset", "finiteSet"},
                                         {"Array", "array"},
                                         {"Vector", "vector"},
                                         {"Option", "option"},
                                         {"Prod", "pair"},
                                         {"Std.HashMap", "map"},
                                         {"Std.TreeMap", "map"}};
    for (const string prefix : {"Stdlib.Arith.PeanoNat.Nat", "Stdlib.ZArith.BinInt.Z"})
        for (const string op : {"add", "mul", "sub", "div", "modulo", "le", "lt", "ge", "gt", "pow"})
            m[prefix + "." + op] = op == "modulo" ? "mod" : op;
    return m;
}();
const std::map<char, string> kinds{{'p', "explicit"}, {'h', "implicit"},  {'s', "strict"},      {'j', "instance"},
                                   {'l', "lambda"},   {'d', "let"},       {'r', "project"},     {'a', "apply"},
                                   {'v', "ref"},      {'i', "inductive"}, {'k', "constructor"}, {'c', "symbol"},
                                   {'n', "number"},   {'u', "sort"},      {'x', "opaque"}};
const std::map<char, string> roles{{'h', "expects"},  {'p', "proposition"}, {'t', "type"},
                                   {'i', "instance"}, {'f', "function"},    {'v', "parameter"}};
size_t arity(const string& t) {
    switch (t.at(0)) {
        case 'p':
        case 'h':
        case 's':
        case 'j':
        case 'l':
            return 2;
        case 'd':
            return 3;
        case 'r':
            return 1;
        case 'a':
            return 1 + number(string_view(t).substr(2));
        case 'x':
            if (t.starts_with("x:unsupported:"))
                return number(string_view(t).substr(14));
            break;
        case 'v':
            (void)number(string_view(t).substr(2));
            break;
        case 'n':
            check(t.size() > 2 && t.find_first_not_of("0123456789", 2) == string::npos, "invalid numeral");
            break;
        default:
            break;
    }
    return 0;
}
const json::Value& get(const json::Value& v, const string& name) {
    auto f = v.find(name);
    check(f != nullptr, "missing field " + name);
    return *f;
}
size_t index(const json::Value& v) {
    double val = v.as_number();
    check(val >= 0 && val < 100000000 && std::trunc(val) == val, "node index");
    return static_cast<size_t>(val);
}
json::Array array(const Set& values) {
    json::Array result;
    for (const auto& item : values)
        result.emplace_back(item);
    return result;
}
int id(size_t n) {
    check(n < 100000000, "node count");
    return static_cast<int>(n);
}
} // namespace
Law lower(const string& syntax, const string& source, const string& origin, const string& metadata,
          const string& sort) {
    check(sort == "data" || sort == "prop", "invalid sort");
    check(metadata.find_first_not_of("hptifv") == string::npos, "unknown binder roles");
    Law law;
    law.sort = sort;
    const auto tokens = split(syntax, ' ');
    std::vector<size_t> stack;
    std::unordered_map<string, size_t> ids;
    for (auto it = tokens.rbegin(); it != tokens.rend(); ++it) {
        const auto& t = *it;
        check(t == "unsupported" || (t.size() >= 2 && t[1] == ':' && kinds.contains(t[0])), "invalid D1 token");
        size_t count = arity(t);
        check(count <= stack.size(), "short D1 tree");
        string key = t;
        if (!count) {
            if (auto existing = ids.find(t); existing != ids.end()) {
                stack.push_back(existing->second);
                continue;
            }
        }
        Node n{t == "unsupported" ? "opaque" : kinds.at(t[0]), t, "-", {}};
        for (size_t j = 0; j < count; ++j) {
            n.args.push_back(stack.back());
            stack.pop_back();
            key += " " + to_string(n.args.back());
        }
        auto [p, inserted] = ids.emplace(std::move(key), law.nodes.size());
        if (inserted) {
            if (n.kind == "apply")
                n.tag = law[n[0]].tag;
            if (t[0] == 'i' || t[0] == 'k' || t[0] == 'c') {
                auto f = tags.find(bare(t.substr(2)));
                n.tag = f == tags.end() ? "foreign" : f->second;
            }
            if (n.kind == "opaque")
                law.gaps.insert(t == "unsupported" ? t : t.substr(2, t.find(':', 2) - 2));
            if (n.kind == "instance" || n.kind == "lambda" || n.kind == "project" || n.kind == "let")
                law.gaps.insert(n.kind);
            if (n.kind == "sort")
                law.gaps.insert("universe");
            if (n.kind == "apply" && law[n[0]].kind == "ref")
                law.gaps.insert("higher-order");
            law.nodes.push_back(std::move(n));
        }
        stack.push_back(p->second);
    }
    check(stack.size() == 1, "trailing D1 syntax");
    law.root = law.result = stack[0];
    while (law[law.result].product()) {
        const auto& n = law[law.result];
        check(law.binders.size() < metadata.size(), "binder count");
        law.binders.push_back({roles.at(metadata[law.binders.size()]), n.token, n[0]});
        law.result = n[1];
    }
    check(law.binders.size() == metadata.size(), "binder count");
    if (source != "lean" && origin == "external")
        law.gaps.insert("external");
    if (sort == "data")
        law.gaps.insert("data");
    size_t cursor = 0;
    std::vector<std::pair<size_t, size_t>> work{{law.root, 0}};
    while (!work.empty()) {
        const auto [i, depth] = work.back();
        work.pop_back();
        const auto& n = law[i];
        check(tokens.at(cursor++) == n.token, "round trip");
        if (n.kind == "ref" && n.index() >= depth) {
            check(law.gaps.contains("unsupported"), "dangling D1 variable");
            law.gaps.insert("opaque-scope");
        }
        for (size_t j = n.args.size(); j > 0; --j)
            work.emplace_back(n[j - 1], depth + (n.binds() && j == n.args.size()));
    }
    check(cursor == tokens.size(), "incomplete D1 round trip");
    return law;
}
string Law::syntax() const {
    std::vector<size_t> stack{root};
    string out;
    while (!stack.empty()) {
        auto& n = nodes.at(stack.back());
        stack.pop_back();
        if (!out.empty())
            out += ' ';
        out += n.token;
        check(out.size() < 536870912, "D1 size");
        stack.insert(stack.end(), n.args.rbegin(), n.args.rend());
    }
    return out;
}
string Record::original() const {
    return "D1\t" + (source == "lean" ? source : string("rocq")) + "\t" + name + "\t" + origin + "\t" + law.syntax() +
           "\t" + types + "\t" + bodies;
}
string Record::serialize() const {
    json::Array binders, nodes;
    for (const auto& b : law.binders)
        binders.emplace_back(json::Array{b.role, b.token, id(b.domain)});
    nodes.reserve(law.nodes.size());
    for (const auto& n : law.nodes) {
        json::Array parts{n.kind, n.token, n.tag};
        parts.reserve(n.args.size() + 3);
        for (auto i : n.args)
            parts.emplace_back(id(i));
        nodes.emplace_back(std::move(parts));
    }
    json::Object body{{"root", id(law.root)}, {"binders", std::move(binders)}, {"result", id(law.result)},
                      {"sort", law.sort},     {"nodes", std::move(nodes)},     {"gaps", array(law.gaps)}};
    json::Object target{{"text", draft.text.empty() ? json::Value() : json::Value(draft.text)},
                        {"missing", array(draft.missing)}};
    return json::Value(json::Object{{"schema", "port-1"},
                                    {"source", source},
                                    {"name", name},
                                    {"origin", origin},
                                    {"types", types},
                                    {"bodies", bodies},
                                    {"law", std::move(body)},
                                    {"draft", std::move(target)}})
        .dump();
}
Record parse_record(string_view text) {
    auto data = json::parse(text);
    check(get(data, "schema").as_string() == "port-1", "record version");
    Record r{get(data, "source").as_string(),
             get(data, "name").as_string(),
             get(data, "origin").as_string(),
             get(data, "types").as_string(),
             get(data, "bodies").as_string(),
             {},
             {}};
    const auto& body = get(data, "law");
    auto& law = r.law;
    law.sort = get(body, "sort").as_string();
    law.root = index(get(body, "root"));
    law.result = index(get(body, "result"));
    for (const auto& item : get(body, "gaps").as_array())
        law.gaps.insert(item.as_string());
    for (const auto& item : get(body, "nodes").as_array()) {
        auto& p = item.as_array();
        Node n{p.at(0).as_string(), p.at(1).as_string(), p.at(2).as_string(), {}};
        for (size_t j = 3; j < p.size(); ++j) {
            const auto v = index(p[j]);
            check(v < law.nodes.size(), "invalid child index");
            n.args.push_back(v);
        }
        check(n.args.size() == arity(n.token), "node arity");
        law.nodes.push_back(std::move(n));
    }
    auto at = law.root;
    for (const auto& item : get(body, "binders").as_array()) {
        const auto& b = item.as_array();
        const auto& n = law[at];
        check(n.product() && n.token == b.at(1).as_string() && n[0] == index(b.at(2)), "binder domain");
        law.binders.push_back({b.at(0).as_string(), n.token, n[0]});
        at = n[1];
    }
    check(at == law.result && !law[at].product(), "invalid conclusion");
    const auto& draft = get(data, "draft");
    r.draft.text = draft.find_string("text").value_or("");
    for (const auto& item : get(draft, "missing").as_array())
        r.draft.missing.insert(item.as_string());
    return r;
}
void corpus(const Path& run, const std::function<void(const Record&)>& fn) {
    rows(run / "dag/shards", [&](const string& line) {
        string id = split(line).at(0);
        auto part = split(id, '-');
        check(part.size() == 2 && (part[0] == "lean" || part[0] == "stdlib" || part[0] == "mathcomp") &&
                  part[1].size() == 2 && part[1].find_first_not_of("0123456789") == string::npos,
              "shard name");
        compressed(run / "dag" / (id + ".gz"), [&](string_view row) { fn(parse_record(row)); });
    });
}
} // namespace math
