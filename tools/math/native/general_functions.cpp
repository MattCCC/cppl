// SPEC: SCHEMA-021, SCHEMA-022, SCHEMA-042, SCHEMA-052.
// Only single-field structures with inverse maps checked by GeneralModels.
// No equations on the represented function are assumed.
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
const std::map<string, Field> fields{
    {"c:SMul", {"c:SMul.smul", 1, 2, 2}}, {"c:Pow", {"c:Pow.pow", 1, 2, 1}},      {"c:VAdd", {"c:VAdd.vadd", 1, 2, 2}},
    {"c:VSub", {"c:VSub.vsub", 2, 2, 1}}, {"c:HAdd", {"c:HAdd.hAdd", 1, 2, 3}},   {"c:HSub", {"c:HSub.hSub", 1, 2, 3}},
    {"c:HMul", {"c:HMul.hMul", 1, 2, 3}}, {"c:HDiv", {"c:HDiv.hDiv", 1, 2, 3}},   {"c:HMod", {"c:HMod.hMod", 1, 2, 3}},
    {"c:HPow", {"c:HPow.hPow", 1, 2, 3}}, {"c:HSMul", {"c:HSMul.hSMul", 1, 2, 3}}};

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
    const auto op = bare(l.raw(n[0]));
    if (op == "c:Matrix" && direct(l, n, 3))
        return op;
    if (op == "c:SetRel" && direct(l, n, 2))
        return op;
    if (op == "c:Vector" && n.args.size() == 3 && predicate_domain(l, n[1]))
        return op;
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
    const auto& field = fields.at(op);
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
        for (const auto& [name, field] : fields)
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
} // namespace math::general
