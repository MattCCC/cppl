#include "cppl/decomposition/decomposition.hpp"
#include "cppl/json/json.hpp"
#include "cppl/source/representation.hpp"
#include "cppl/vir/expr.hpp"
#include "cppl/vir/ids.hpp"
#include "cppl/vir/module.hpp"
#include "cppl/vir/types.hpp"
#include "decode.hpp"
#include "wire.hpp"

#include <algorithm>
#include <cstddef>
#include <cstdint>
#include <map>
#include <optional>
#include <string>
#include <utility>
#include <variant>
#include <vector>

namespace cppl::interchange::detail {
namespace {
using Kind = source::RepresentationKind;
using Sum = decomposition::SumDecomposition;

// These are explicit abstract value models. The input supplies neither
// native representation identity nor projections, discriminators or proof.
Sum partition(const vir::Expr& subject) {
    require(subject.type.is_value() && source::is_sum(subject.type.representation.kind),
            "expected a resolved sum subject");
    auto model = decomposition::decompose({subject, subject.provenance.range.begin});
    auto* sum = std::get_if<Sum>(&model);
    require(sum && !sum->cases.empty() && sum->exhaustiveness == decomposition::ExhaustivenessModel::ResidualRequired,
            "unsupported sum partition");
    return std::move(*sum);
}

std::size_t resolve_case(const Sum& sum, const Value& label) {
    const auto& text = label.as_string();
    for (std::size_t i = 0; i < sum.cases.size(); ++i)
        if (sum.cases[i].label.text == text)
            return i;
    require(sum.residual.text == text, "unknown sum case");
    return sum.cases.size();
}

const auto& bindings(const Sum& sum, std::size_t index) {
    return index == sum.cases.size() ? sum.residual_bindings : sum.cases.at(index).bindings;
}

// The registered provider builds expressions with no submission-local IDs.
// Only a bound variable may be projected, so copying a test cannot repeat
// any computation or create a new read of mutable storage.
void number(Decoder& decoder, vir::Expr& expr) {
    expr.id = decoder.fresh(expr.type).id;
    if (auto* binary = std::get_if<vir::Binary>(&expr.node)) {
        for (auto& part : binary->operands)
            number(decoder, part);
    } else if (auto* projection = std::get_if<vir::Projection>(&expr.node)) {
        number(decoder, projection->operands.at(0));
    } else {
        require(std::holds_alternative<vir::IntLiteral>(expr.node) ||
                    std::holds_alternative<vir::ParameterRef>(expr.node) ||
                    std::holds_alternative<vir::PlaceRef>(expr.node),
                "invalid sum observation");
    }
}

vir::Expr condition(Decoder& decoder, const Sum& sum, std::size_t index) {
    if (index < sum.cases.size()) {
        auto test = sum.cases.at(index).discriminator;
        number(decoder, test);
        return test;
    }
    // The complement is determined here from the complete provider list.
    std::optional<vir::Expr> residual;
    for (const auto& item : sum.cases) {
        auto test = item.discriminator;
        number(decoder, test);
        auto missing = decoder.fresh(vir::Type::boolean());
        missing.node = vir::Negation{{std::move(test)}};
        if (!residual) {
            residual = std::move(missing);
        } else {
            auto both = decoder.fresh(vir::Type::boolean());
            both.node = vir::Binary{vir::BinaryOp::And, {std::move(*residual), std::move(missing)}};
            residual = std::move(both);
        }
    }
    if (!residual)
        throw json::Error("empty sum partition");
    return std::move(*residual);
}

vir::Expr construct(Decoder& decoder, const json::Array& items, std::size_t depth) {
    require(decoder.executable && items.size() == 4, "expected make, sum type, case and payload or null in a body");
    auto value = decoder.fresh(decoder.type(items.at(1)));
    const auto sum = partition(value);
    const auto index = resolve_case(sum, items.at(2));
    const auto& bound = bindings(sum, index);
    require(bound.empty() == items.back().is_null() && bound.size() <= 1, "wrong constructor payload");
    const auto& members = std::get<vir::ValueType>(value.type.node).projections;
    const auto tag = value.type.representation.kind == Kind::Variant ? index : (index == 0 ? 1U : 0U);
    auto state = decoder.fresh(members.front());
    state.node = vir::IntLiteral{static_cast<std::int64_t>(tag)};
    vir::Aggregate result;
    result.operands.push_back(std::move(state));
    for (std::size_t i = 1; i < members.size(); ++i) {
        if (!bound.empty() && i == index + 1) {
            auto payload = decoder.expression(items.back(), depth + 1);
            require(payload.type == members[i], "constructor payload type mismatch");
            result.operands.push_back(std::move(payload));
        } else {
            // Inactive observations have a deterministic encoding. There
            // is no public operation that can read or compare them.
            auto inactive = decoder.fresh(members[i]);
            if (members[i].is_float())
                inactive.node = vir::Floating{vir::Floating::Op::Literal, 0, {}};
            else
                inactive.node = vir::IntLiteral{0};
            result.operands.push_back(std::move(inactive));
        }
    }
    value.node = std::move(result);
    return value;
}
} // namespace

vir::Expr Decoder::fresh(const vir::Type& type) {
    require(expressions < 2048, "expression budget exhausted");
    vir::Expr result_expr;
    result_expr.id = vir::ExprId{++expressions};
    result_expr.provenance.range.begin = at;
    result_expr.type = type;
    return result_expr;
}

vir::Type Decoder::sum_type(const Value& description, const std::map<std::string, vir::Type>& scalars) const {
    needs("sums");
    const auto& kind = field(description, "kind").as_string();
    auto model = vir::Type::value();
    auto& signature = std::get<vir::ValueType>(model.node).projections;
    auto& rep = model.representation;
    const auto payload = [&](const Value& name) {
        require(scalars.contains(name.as_string()), "expected builtin scalar payload type");
        signature.push_back(type(name));
    };
    if (kind == "variant") {
        fields(description, {"kind", "alternatives"});
        const auto& alternatives = field(description, "alternatives").as_array();
        require(!alternatives.empty() && alternatives.size() <= 8, "expected one to eight alternatives");
        rep.kind = Kind::Variant;
        signature.push_back(vir::Type::integer(32, false));
        for (const auto& member : alternatives)
            payload(member);
    } else {
        require(kind == "optional" || kind == "expected", "unknown sum representation");
        signature.push_back(vir::Type::boolean());
        payload(field(description, "value"));
        if (kind == "optional") {
            fields(description, {"kind", "value"});
            rep.kind = Kind::Optional;
        } else {
            fields(description, {"kind", "value", "error"});
            rep.kind = Kind::Expected;
            payload(field(description, "error"));
        }
    }
    rep.identity = "vir.sum.v1/" + fingerprint(description);
    rep.name = kind;
    return model;
}

vir::Expr Decoder::sum_expression(const json::Array& items, std::size_t depth, bool tail) {
    needs("sums");
    const auto& op = items.front().as_string();
    if (op == "make")
        return construct(*this, items, depth);
    require(items.size() == (op == "when" ? 5 : 3) && items.at(1).is_string(), "expected a named sum subject");
    auto subject = expression(items.at(1), depth + 1);
    const auto sum = partition(subject);
    if (op == "is")
        return condition(*this, sum, resolve_case(sum, items.back()));

    const auto arm = [&](std::size_t index, const Value& binder, const Value& body) {
        const auto& bound = bindings(sum, index);
        require(bound.size() <= 1 && bound.empty() == binder.is_null(), "wrong case binder count");
        if (bound.empty())
            return expression(body, depth + 1, tail);
        const auto name = identifier(binder);
        require(name != "result" && !std::ranges::contains(scope, name, &vir::Parameter::name) &&
                    locals.emplace(name, bound.front().value).second,
                "shadowed case binder");
        auto term = expression(body, depth + 1, tail);
        locals.erase(name);
        return term;
    };
    if (op == "when") {
        require(!executable, "when requires a logical clause");
        const auto index = resolve_case(sum, items.at(2));
        auto claim = arm(index, items.at(3), items.back());
        require(claim.type.is_boolean() || claim.type.is_proposition(), "expected case predicate");
        auto guarded = fresh(vir::Type::proposition());
        guarded.node = vir::Implication{{condition(*this, sum, index), std::move(claim)}};
        return guarded;
    }
    needs("branches");
    require(executable && tail, "match requires a function result position");
    require(sum.cases.size() <= 8 - branches, "case branch budget exceeded");
    branches += sum.cases.size();
    vir::CaseSplit split;
    split.residual = true;
    split.discriminators = static_cast<std::uint32_t>(sum.cases.size());
    split.operands.push_back(std::move(subject));
    for (std::size_t i = 0; i < sum.cases.size(); ++i)
        split.operands.push_back(condition(*this, sum, i));
    const auto& arms = items.back().as_array();
    require(arms.size() == sum.cases.size() + 1, "non-exhaustive sum match");
    std::vector<bool> used(arms.size());
    std::optional<vir::Type> returned;
    for (const auto& item : arms) {
        const auto& parts = item.as_array();
        require(parts.size() == 3, "expected case, binder or null and result");
        const auto index = resolve_case(sum, parts.front());
        require(!used.at(index), "duplicate sum arm");
        used[index] = true;
        auto body = arm(index, parts.at(1), parts.back());
        require(!body.type.is_proposition() && (!returned || *returned == body.type), "incompatible sum arm type");
        returned = body.type;
        vir::CaseSplit::Arm branch;
        if (index < sum.cases.size())
            branch.descriptor = static_cast<std::uint32_t>(index);
        branch.label = parts.front().as_string();
        branch.location = body.provenance.range.begin;
        split.arms.push_back(std::move(branch));
        split.operands.push_back(std::move(body));
    }
    if (!returned)
        throw json::Error("empty sum match");
    auto match = fresh(*returned);
    match.node = std::move(split);
    return match;
}
} // namespace cppl::interchange::detail
