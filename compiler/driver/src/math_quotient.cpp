// SPEC: SCHEMA-012. Only the relation and a checked lift can open a
// representative. Their side conditions are independent ordinary Laws.
#include "math_elaboration.hpp"
#include "math_schema.hpp"

#include <string>
#include <utility>

namespace cppl::driver::math::detail {
namespace {
bool scalar(const Type& type) {
    return type.kind == Kind::Natural || type.kind == Kind::Integer || type.kind == Kind::Boolean;
}
} // namespace
Ptr Elaborator::relation(const Node& decl, const Ptr& lhs, const Ptr& rhs) {
    check(lhs->type.kind == Kind::Quotient && lhs->type.name == decl.text && lhs->type == rhs->type, decl,
          "wrong quotient relation");
    const auto& carrier = lhs->type.parts[0];
    Scope local;
    bind_name(local, decl[0][0], term(carrier, lhs->text));
    bind_name(local, decl[0][1], term(carrier, rhs->text));
    return require_type(evaluate(decl[1], local), {Kind::Proposition}, decl);
}
Ptr Elaborator::lifted(const Node& decl, const Ptr& arg) {
    check(arg->type.kind == Kind::Quotient && arg->type.name == decl[0][0][0].text, decl, "wrong quotient argument");
    Scope local;
    bind_name(local, decl[0][0], term(arg->type.parts[0], arg->text));
    const auto result = resolve(decl[1], {});
    check(scalar(result), decl, "lift requires a scalar result");
    return require_type(evaluate(decl[2], local), result, decl);
}
std::string Elaborator::quotient_obligations(const Node& decl) {
    const bool lift = decl.form == Form::Lift;
    check(decl[0].parts.size() == (lift ? 1U : 2U), decl, "quotient or lift arity");
    const Node* quotient = &decl;
    if (lift) {
        const auto& domain = decl[0][0][0];
        auto it = declarations_.find(domain.text);
        check(domain.form == Form::Name && it != declarations_.end() && it->second->form == Form::Quotient, domain,
              "expected earlier quotient");
        quotient = it->second;
        used_.insert(quotient->text);
    }
    const auto carrier = resolve((*quotient)[0][0][0], {});
    check(scalar(carrier) && resolve((*quotient)[0][1][0], {}) == carrier, *quotient,
          "quotient requires one scalar carrier");
    Type q{Kind::Quotient, quotient->text, {carrier}};
    const auto x = term(q, "schemaA"), y = term(q, "schemaB"), z = term(q, "schemaC");
    const auto type = carrier.carrier();
    const auto one = type + " schemaA", two = one + ", " + type + " schemaB", three = two + ", " + type + " schemaC";
    auto law = [&](const std::string& suffix, const std::string& params, const std::string& premise,
                   const std::string& goal) {
        const auto name = decl.text + suffix;
        reserve({Form::Name, name, decl.line});
        return "law " + name + "(" + params + ")" + (premise.empty() ? "" : " expects (" + premise + ")") +
               " proves (" + goal + ");\n";
    };
    const auto xy = relation(*quotient, x, y)->text;
    if (lift) {
        const auto a = lifted(decl, x);
        const auto b = lifted(decl, y);
        return law("Independent", two, xy, "(" + a->text + " == " + b->text + ")");
    }
    std::string result = law("Reflexive", one, "", relation(decl, x, x)->text);
    result += law("Symmetric", two, xy, relation(decl, y, x)->text);
    const auto yz = relation(decl, y, z);
    result += law("Transitive", three, "(" + xy + " && " + yz->text + ")", relation(decl, x, z)->text);
    return result;
}
} // namespace cppl::driver::math::detail
