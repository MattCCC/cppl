#include "cppl/json/json.hpp"
#include "cppl/vir/expr.hpp"
#include "cppl/vir/ids.hpp"
#include "cppl/vir/module.hpp"
#include "cppl/vir/types.hpp"
#include "decode.hpp"

#include <algorithm>
#include <bit>
#include <charconv>
#include <cstddef>
#include <cstdint>
#include <iterator>
#include <map>
#include <string>
#include <system_error>
#include <utility>
#include <variant>
#include <vector>

namespace cppl::interchange::detail {
namespace {

using B = vir::BinaryOp;
using F = vir::Floating::Op;
using C = vir::Connective::Kind;
const auto& comparisons() {
    static const std::map<std::string, B> table{{"eq", B::Equal},     {"ne", B::NotEqual}, {"lt", B::Less},
                                                {"le", B::LessEqual}, {"gt", B::Greater},  {"ge", B::GreaterEqual}};
    return table;
}

const auto& arithmetic() {
    static const std::map<std::string, B> table{{"add", B::Add},     {"sub", B::Sub},      {"mul", B::Mul},
                                                {"div", B::Div},     {"rem", B::Rem},      {"bitAnd", B::BitAnd},
                                                {"bitOr", B::BitOr}, {"bitXor", B::BitXor}};
    return table;
}

template <class Integer> Integer number(const Value& value) {
    const auto& text = value.as_string();
    require(text.size() <= 20, "literal exceeds encoding");
    Integer result{};
    auto parsed = std::from_chars(text.data(), text.data() + text.size(), result);
    require(parsed.ec == std::errc{} && std::to_string(result) == text, "invalid or out-of-range decimal");
    return result;
}

void literal(vir::Expr& expr, const Value& value) {
    if (expr.type.is_float()) {
        const auto bits = number<std::uint64_t>(value);
        const auto width = std::get<vir::FloatType>(expr.type.node).width;
        require(width == 64 || bits <= 0xffffffffULL, "floating encoding exceeds width");
        expr.node = vir::Floating{F::Literal, bits, {}};
        return;
    }
    const auto scalar = expr.type.is_boolean() ? vir::IntType{1, false} : expr.type.integer_type();
    if (scalar.is_signed || scalar.width == 0) {
        const auto n = number<std::int64_t>(value);
        require(scalar.is_signed || n >= 0, "negative natural literal");
        if (scalar.width != 0 && scalar.width < 64) {
            const auto bound = std::int64_t{1} << (scalar.width - 1);
            require(n >= -bound && n < bound, "signed literal exceeds width");
        }
        expr.node = vir::IntLiteral{n};
    } else {
        const auto n = number<std::uint64_t>(value);
        require(scalar.width == 64 || n < (std::uint64_t{1} << scalar.width), "unsigned literal exceeds width");
        expr.node = vir::IntLiteral{std::bit_cast<std::int64_t>(n)};
    }
}

bool logical(const vir::Expr& value) {
    return value.type.is_boolean() || value.type.is_proposition();
}

void binary(vir::Expr& result, const std::string& op, vir::Expr left, vir::Expr right, bool executable) {
    const auto type = left.type;
    static const std::map<std::string, C> connectives{
        {"all", C::Conjunction}, {"any", C::Disjunction}, {"iff", C::Equivalence}};
    const bool compare = comparisons().contains(op);
    if (connectives.contains(op) || op == "implies") {
        require(!executable && logical(left) && logical(right), "expected two propositions");
        result.type = vir::Type::proposition();
        if (op == "implies")
            result.node = vir::Implication{{std::move(left), std::move(right)}};
        else
            result.node = vir::Connective{connectives.at(op), {std::move(left), std::move(right)}};
        return;
    }
    require(type == right.type && !type.is_proposition(), "incompatible operand types");
    require(!type.is_value(), "sum operands require a state observation or matching arm");
    result.type = compare ? vir::Type::boolean() : type;
    if (type.is_float()) {
        static const std::map<std::string, F> floating{
            {"eq", F::Equal},        {"ne", F::NotEqual}, {"lt", F::Less}, {"le", F::LessEqual}, {"gt", F::Greater},
            {"ge", F::GreaterEqual}, {"add", F::Add},     {"sub", F::Sub}, {"mul", F::Mul},      {"div", F::Div}};
        require(floating.contains(op), "unsupported floating operation");
        result.node = vir::Floating{floating.at(op), 0, {std::move(left), std::move(right)}};
        return;
    }
    B operation{};
    if (compare) {
        require(!type.is_boolean() || op == "eq" || op == "ne", "no ordering on bool");
        operation = comparisons().at(op);
    } else if (type.is_boolean()) {
        require(op == "and" || op == "or", "unsupported Boolean operation");
        operation = op == "and" ? B::And : B::Or;
    } else {
        require(arithmetic().contains(op), "unknown arithmetic operation");
        require(!type.is_domain() || op == "add" || op == "sub" || op == "mul" || op == "div" || op == "rem",
                "operation outside the mathematical domain");
        operation = arithmetic().at(op);
    }
    result.node = vir::Binary{operation, {std::move(left), std::move(right)}};
}

} // namespace

std::string binary_name(vir::BinaryOp operation) {
    if (operation == B::And || operation == B::Or)
        return operation == B::And ? "and" : "or";
    for (const auto* table : {&arithmetic(), &comparisons()})
        for (const auto& [name, op] : *table)
            if (op == operation)
                return name;
    throw json::Error("unsupported binary operator");
}

vir::Expr Decoder::predicate(const Value& value) {
    auto claim = expression(value);
    require(logical(claim), "expected a proposition or Boolean predicate");
    return claim;
}

vir::Expr Decoder::expression(const Value& value, std::size_t depth, bool tail) {
    require(depth < 32 && expressions < 2048, "expression budget exhausted");
    vir::Expr expr;
    expr.id = vir::ExprId{++expressions};
    expr.provenance.range.begin = at;
    if (value.is_string()) {
        if (const auto local = locals.find(value.as_string()); local != locals.end()) {
            expr.type = local->second.type;
            expr.node = local->second.node;
            if (auto* projection = std::get_if<vir::Projection>(&expr.node)) {
                require(expressions < 2048, "expression budget exhausted");
                projection->operands.at(0).id = vir::ExprId{++expressions};
            }
            return expr;
        }
        const auto found = std::ranges::find(scope, value.as_string(), &vir::Parameter::name);
        require(found != scope.end(), "unbound variable");
        expr.type = found->type;
        expr.node = vir::ParameterRef{static_cast<std::uint32_t>(std::distance(scope.begin(), found)), found->name};
        return expr;
    }
    const auto& items = value.as_array();
    require(!items.empty(), "empty expression");
    const auto& op = items.front().as_string();
    const auto arity = [&items](std::size_t count) {
        require(items.size() == count + 1, "wrong expression arity");
    };
    const auto read = [&](std::size_t index) {
        return expression(items.at(index), depth + 1);
    };
    if (op == "is" || op == "when" || op == "match" || op == "make")
        return sum_expression(items, depth, tail);
    if (op == "literal") {
        arity(2);
        expr.type = type(items.at(1));
        require(!expr.type.is_value(), "a sum requires a constructor");
        literal(expr, items.back());
    } else if (op == "at") {
        arity(2);
        const auto previous = at;
        at = position(items.at(1));
        expr = expression(items.at(2), depth + 1, tail);
        at = previous;
    } else if (op == "forall" || op == "exists") {
        arity(2);
        needs("quantifiers");
        require(!executable, "quantifier in function body");
        const auto saved = scope.size();
        std::vector<vir::Type> binders;
        for (auto parameter : parameters(items.at(1))) {
            require(scope.size() < 32 && !locals.contains(parameter.name) &&
                        !std::ranges::contains(scope, parameter.name, &vir::Parameter::name),
                    "shadowed or excessive binder");
            binders.push_back(parameter.type);
            scope.push_back(std::move(parameter));
        }
        auto body = read(2);
        scope.resize(saved);
        require(logical(body) && !binders.empty(), "invalid quantified predicate");
        expr.type = vir::Type::proposition();
        if (op == "forall")
            expr.node = vir::Universal{std::move(binders), {std::move(body)}};
        else
            expr.node = vir::Existential{std::move(binders), {std::move(body)}};
    } else if (op == "call") {
        arity(2);
        needs("calls");
        require(executable && ++calls <= 8, "calls require a function body and a bounded call count");
        const auto target = resolve(items.at(1).as_string());
        const auto& functions = result.module.functions;
        const auto found = std::ranges::find(functions, target, &vir::Function::qualified_name);
        require(found != functions.end(), "call needs a preceding checked body");
        const auto& arguments = items.back().as_array();
        require(arguments.size() == found->parameters.size(), "wrong call arity");
        vir::Call call{found->symbol, target, {}};
        for (const auto& argument : arguments) {
            auto term = expression(argument, depth + 1);
            require(term.type == found->parameters.at(call.arguments.size()).type, "call argument type mismatch");
            call.arguments.push_back(std::move(term));
        }
        expr.type = found->result;
        expr.node = std::move(call);
    } else if (op == "if") {
        arity(3);
        needs("branches");
        require(executable && ++branches <= 8, "conditional outside body or branch budget exceeded");
        auto condition = read(1);
        auto yes = expression(items.at(2), depth + 1, tail);
        auto no = expression(items.at(3), depth + 1, tail);
        require(condition.type.is_boolean() && yes.type == no.type && !yes.type.is_proposition(),
                "invalid condition or incompatible continuations");
        expr.type = yes.type;
        expr.node = vir::Conditional{{std::move(condition), std::move(yes), std::move(no)}};
    } else if (op == "not" || op == "neg") {
        arity(1);
        auto term = read(1);
        expr.type = term.type;
        if (op == "not") {
            require(term.type.is_boolean(), "expected bool");
            expr.node = vir::Negation{{std::move(term)}};
        } else if (term.type.is_float()) {
            expr.node = vir::Floating{F::Neg, 0, {std::move(term)}};
        } else {
            require(term.type.is_integer() && (!term.type.is_domain() || term.type.integer_type().is_signed),
                    "invalid negation domain");
            expr.node = vir::Minus{{std::move(term)}};
        }
    } else if (op == "convert") {
        arity(2);
        expr.type = type(items.at(1));
        auto term = read(2);
        require(expr.type.is_integer() && term.type.is_integer() && (!term.type.is_domain() || expr.type.is_domain()),
                "unsupported integer conversion");
        expr.node = vir::Conversion{{std::move(term)}, true};
    } else {
        arity(2);
        auto left = read(1);
        auto right = read(2);
        if (executable && (op == "and" || op == "or")) {
            needs("branches");
            require(++branches <= 8, "short-circuit budget exceeded");
        }
        binary(expr, op, std::move(left), std::move(right), executable);
    }
    return expr;
}

} // namespace cppl::interchange::detail
