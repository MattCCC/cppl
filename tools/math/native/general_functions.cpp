// SPEC: SCHEMA-021, SCHEMA-022, SCHEMA-042, SCHEMA-052.
// Single-field structures have inverse maps checked by GeneralModels.
// Order structures retain all fields and laws checked by Collections.lean.
#include "general_collections.hpp"
#include "general_models.hpp"
#include "io.hpp"
#include "law.hpp"

#include <cstddef>
#include <map>
#include <optional>
#include <string>

namespace math::general {
namespace {
struct Field {
    string projection;
    size_t left, right, result;
};
const std::map<string, Field>& operationFields() {
    static const std::map<string, Field> fields{
        {"c:SMul", {"c:SMul.smul", 1, 2, 2}},   {"c:Pow", {"c:Pow.pow", 1, 2, 1}},
        {"c:VAdd", {"c:VAdd.vadd", 1, 2, 2}},   {"c:VSub", {"c:VSub.vsub", 2, 2, 1}},
        {"c:HAdd", {"c:HAdd.hAdd", 1, 2, 3}},   {"c:HSub", {"c:HSub.hSub", 1, 2, 3}},
        {"c:HMul", {"c:HMul.hMul", 1, 2, 3}},   {"c:HDiv", {"c:HDiv.hDiv", 1, 2, 3}},
        {"c:HMod", {"c:HMod.hMod", 1, 2, 3}},   {"c:HPow", {"c:HPow.hPow", 1, 2, 3}},
        {"c:HSMul", {"c:HSMul.hSMul", 1, 2, 3}}};
    return fields;
}

bool direct(const Law& l, const Node& n, size_t count) {
    if (n.args.size() != count + 1)
        return false;
    for (size_t j = 1; j <= count; ++j)
        if (!predicate_domain(l, n[j]))
            return false;
    return true;
}
} // namespace

string binary_model(const Law& l, const Node& n) {
    if (n.kind != "apply" || l[n[0]].kind != "symbol")
        return {};
    auto op = bare(l.raw(n[0]));
    if (op == "c:Matrix" && direct(l, n, 3))
        return op;
    if (op == "c:SetRel" && direct(l, n, 2))
        return op;
    if (op == "c:Vector" && n.args.size() == 3 && predicate_domain(l, n[1]))
        return op;
    const auto& fields = operationFields();
    if (fields.contains(op) && direct(l, n, fields.at(op).result == 3 ? 3 : 2))
        return op;
    return {};
}

string binary_type(const Node& n, const string& op, const Render& type, const Render& term) {
    if (op == "c:Vector") {
        const auto a = type(n[1]), length = term(n[2]);
        return "@Sized<" + a + ",(" + length + ")>";
    }
    const auto a = type(n[1]), b = type(n[2]);
    if (op == "c:SetRel")
        return "@Fn<" + a + "," + b + ",@Prop>";
    if (op == "c:Matrix")
        return "@Fn<" + a + "," + b + "," + type(n[3]) + ">";
    const auto& field = operationFields().at(op);
    const auto result = field.result == 3 ? type(n[3]) : field.result == 1 ? a : b;
    return "@Fn<" + (field.left == 1 ? a : b) + "," + (field.right == 1 ? a : b) + "," + result + ">";
}

std::optional<Projection> binary_projection(const Law& l, const Node& n) {
    if (n.args.size() != 6 && n.args.size() != 7)
        return {};
    const auto op = bare(l.raw(n[0]));
    const auto k = n.args.size() - 3;
    const auto& d = l[n[k]];
    if (d.kind == "ref") {
        for (const auto& [name, field] : operationFields())
            if (op == field.projection && k == (field.result == 3 ? 4U : 3U))
                return Projection{name, n[k], n[k + 1], n[k + 2]};
        return {};
    }
    // Only the pinned homogeneous lifting dictionaries have these
    // projections. Require both the original carriers and result carrier.
    const bool power = op == "c:HPow.hPow";
    if ((!power && op != "c:HSMul.hSMul") || k != 4 || d.token != "a:3" || l[d[3]].kind != "ref" || d[1] != n[1] ||
        d[2] != n[2] || n[3] != (power ? n[1] : n[2]))
        return {};
    const auto& lift = l.raw(d[0]);
    const string prefix = power ? "c:instHPow@[" : "c:instHSMul@[";
    if (!lift.starts_with(prefix) || !lift.ends_with(']'))
        return {};
    const auto args = lift.substr(prefix.size(), lift.size() - prefix.size() - 1);
    const auto comma = args.find("%2C%20");
    if (comma == string::npos)
        return {};
    const auto output = power ? args.substr(0, comma) : args.substr(comma + 6);
    if (l.raw(n[0]) != op + "@[" + args + "%2C%20" + output + "]")
        return {};
    return Projection{power ? "c:Pow" : "c:SMul", d[3], n[5], n[6]};
}

// SCHEMA-023,041..044,052. Explicit fields for one exact source dictionary.
// Two dictionaries over the same carrier still have distinct parameters.
string Collections::orderBinder(const Binder& b, Strings& parameters, Strings& conditions) const {
    const auto& n = law[b.domain];
    if (b.role != "instance" || n.token != "a:1")
        return {};
    const auto head = bare(law.raw(n[0]));
    const bool primitive = head == "c:LE" || head == "c:LT" || head == "c:Max" || head == "c:Min";
    const bool lattice = head == "c:Lattice" || head == "c:DistribLattice";
    const bool join = head == "c:SemilatticeSup" || lattice;
    const bool meet = head == "c:SemilatticeInf" || lattice;
    if (!primitive && !join && !meet && head != "c:Preorder" && head != "c:PartialOrder")
        return {};
    try {
        const auto a = carrier(n[1], scope.size());
        const auto kind = head.substr(2);
        need(app(b.domain, a.at(kind), 1));
        const auto model = "order:" + kind;
        const auto num = std::to_string(scope.size());
        const auto le = "x" + num;
        const auto lt = le + "Strict";
        const auto fn = "@Fn<" + a.type + "," + a.type + ",";
        const auto relation = fn + "@Prop> ";
        const auto operation = fn + a.type + "> ";
        parameters.push_back((kind == "Min" || kind == "Max" ? operation : relation) + le);
        if (primitive)
            return model;
        parameters.push_back(relation + lt);
        const auto x = "orderA" + num, y = "orderB" + num, z = "orderC" + num;
        const auto one = "forall (" + a.type + " " + x;
        const auto two = one + ", " + a.type + " " + y;
        const auto three = two + ", " + a.type + " " + z;
        auto below = [&](const string& left, const string& right) {
            return le + "(" + left + ", " + right + ")";
        };
        const auto xy = below(x, y), yx = below(y, x);
        conditions.push_back(one + "){" + below(x, x) + "}");
        conditions.push_back(three + "){(" + xy + " ==> (" + below(y, z) + " ==> " + below(x, z) + "))}");
        conditions.push_back(two + "){(" + lt + "(" + x + ", " + y + ") <==> (" + xy + " && (!" + yx + ")))}");
        if (kind == "Preorder")
            return model;
        conditions.push_back(two + "){(" + xy + " ==> (" + yx + " ==> (" + x + " == " + y + ")))}");
        if (join) {
            parameters.push_back(operation + le + "Join");
            const auto sup = le + "Join(" + x + ", " + y + ")";
            conditions.push_back(two + "){" + below(x, sup) + "}");
            conditions.push_back(two + "){" + below(y, sup) + "}");
            conditions.push_back(three + "){(" + below(x, z) + " ==> (" + below(y, z) + " ==> " + below(sup, z) +
                                 "))}");
        }
        if (meet) {
            parameters.push_back(operation + le + "Meet");
            const auto inf = le + "Meet(" + x + ", " + y + ")";
            conditions.push_back(two + "){" + below(inf, x) + "}");
            conditions.push_back(two + "){" + below(inf, y) + "}");
            conditions.push_back(three + "){(" + below(x, y) + " ==> (" + below(x, z) + " ==> " +
                                 below(x, le + "Meet(" + y + ", " + z + ")") + "))}");
        }
        if (kind == "DistribLattice") {
            const auto left = le + "Meet(" + le + "Join(" + x + ", " + y + "), " + le + "Join(" + x + ", " + z + "))";
            const auto right = le + "Join(" + x + ", " + le + "Meet(" + y + ", " + z + "))";
            conditions.push_back(three + "){" + below(left, right) + "}");
        }
        return model;
    } catch (const Unsupported&) {
        return {};
    }
}

string Collections::orderField(size_t i, const Carrier& a, string expected, const string& field) const {
    // Every edge is an exact class projection at the original carrier.
    // The graph is acyclic. In particular a Preorder never projects to
    // a PartialOrder and a bare LE supplies no strict comparison.
    while (law[i].kind != "ref") {
        const auto& n = law[i];
        need(n.token == "a:2" && carrier(n[1], scope.size()) == a);
        const auto edge = law.raw(n[0]);
        if (expected == "LE" || expected == "LT") {
            need(edge == a.at("Preorder.to" + expected));
            expected = "Preorder";
        } else if (expected == "Preorder") {
            need(edge == a.at("PartialOrder.toPreorder"));
            expected = "PartialOrder";
        } else if (expected == "PartialOrder") {
            need(edge == a.at("SemilatticeSup.toPartialOrder") || edge == a.at("SemilatticeInf.toPartialOrder"));
            expected = edge == a.at("SemilatticeSup.toPartialOrder") ? "SemilatticeSup" : "SemilatticeInf";
        } else if (expected == "Min" || expected == "Max") {
            const string parent = expected == "Max" ? "SemilatticeSup" : "SemilatticeInf";
            need(edge == a.at(expected == "Max" ? "SemilatticeSup.toMax" : "SemilatticeInf.toMin"));
            expected = parent;
        } else if (expected == "Lattice") {
            need(edge == a.at("DistribLattice.toLattice"));
            expected = "DistribLattice";
        } else {
            need((expected == "SemilatticeSup" || expected == "SemilatticeInf") &&
                 edge == a.at("Lattice.to" + expected));
            expected = "Lattice";
        }
        i = n[2];
    }
    const auto p = position(i, scope.size());
    const auto& binding = scope[p];
    const auto d = domainOf(binding);
    need(binding.role == "instance" && binding.model == "order:" + expected && app(d, a.at(expected), 1) &&
         carrier(law[d][1], p) == a);
    if (expected == "LT" || expected == "Max" || expected == "Min")
        return binding.name;
    return binding.name + field;
}

string Collections::orderCall(size_t i, const Carrier& a, bool relation, size_t& budget) const {
    need(budget != 0);
    --budget;
    const auto& n = law[i];
    if (!relation && n.kind == "ref")
        return value(i, a);
    need(n.token == "a:4" && carrier(n[1], scope.size()) == a);
    const auto& name = law.raw(n[0]);
    string fn;
    bool reverse = false;
    if (relation) {
        reverse = name == a.at("GE.ge") || name == a.at("GT.gt");
        const bool strict = name == a.at("LT.lt") || name == a.at("GT.gt");
        need(reverse || strict || name == a.at("LE.le"));
        fn = orderField(n[2], a, strict ? "LT" : "LE", strict ? "Strict" : "");
    } else if (name == a.at("Max.max") || name == a.at("Min.min")) {
        const bool join = name == a.at("Max.max");
        fn = orderField(n[2], a, join ? "Max" : "Min", join ? "Join" : "Meet");
    } else {
        const bool join = name == a.at("SemilatticeSup.sup");
        need(join || name == a.at("SemilatticeInf.inf") || name == a.at("Lattice.inf"));
        const string parent = join ? "SemilatticeSup" : name == a.at("Lattice.inf") ? "Lattice" : "SemilatticeInf";
        fn = orderField(n[2], a, parent, join ? "Join" : "Meet");
    }
    const auto left = orderCall(n[reverse ? 4 : 3], a, false, budget);
    const auto right = orderCall(n[reverse ? 3 : 4], a, false, budget);
    return fn + "(" + left + ", " + right + ")";
}

string Collections::orderObservation(size_t i) const {
    const auto& n = law[i];
    if (n.token != "a:4")
        return {};
    const auto name = bare(law.raw(n[0]));
    const bool relation = name == "c:LE.le" || name == "c:LT.lt" || name == "c:GE.ge" || name == "c:GT.gt";
    if (!relation && name != "c:Min.min" && name != "c:Max.max" && name != "c:SemilatticeInf.inf" &&
        name != "c:SemilatticeSup.sup" && name != "c:Lattice.inf")
        return {};
    try {
        size_t budget = 128;
        return orderCall(i, carrier(n[1], scope.size()), relation, budget);
    } catch (const Unsupported&) {
        return {};
    }
}
} // namespace math::general
