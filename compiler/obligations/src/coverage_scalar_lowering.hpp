#pragma once

// Independent scalar specification lowering for the coverage gate. Do not
// call the production lowerer, its definedness collector, combine(), or its
// quantifier closing helpers. The kernel constructors, normalization and
// predicate convention are shared. Unsupported forms return no independent
// result; the general coverage gate still checks those declarations.
#include "coverage_bit_values.hpp"
#include "cppl/kernel/context.hpp"
#include "cppl/kernel/proposition.hpp"
#include "cppl/kernel/substitution.hpp"
#include "cppl/kernel/term.hpp"
#include "cppl/kernel/types.hpp"
#include "cppl/vir/expr.hpp"
#include "cppl/vir/module.hpp"
#include "cppl/vir/types.hpp"

#include <algorithm>
#include <cstddef>
#include <cstdint>
#include <iterator>
#include <optional>
#include <ranges>
#include <utility>
#include <variant>
#include <vector>

namespace cppl::obligations::detail::coverage_scalar {

inline bool natural_type(const vir::Type& type) {
    return type.is_domain() && !type.integer_type().is_signed;
}

inline std::optional<kernel::Type> scalar_type(const vir::Type& type) {
    if (type.is_refined())
        return std::nullopt;
    // @N and @Z erase to the same core type, but @N has its own binder
    // membership and operation conditions, constructed below.
    if (type.is_domain())
        return kernel::Type{kernel::kMathInteger};
    if (type.is_boolean())
        return kernel::Type{kernel::kBoolean};
    if (type.is_float()) {
        switch (std::get<vir::FloatType>(type.node).width) {
            case 32:
                return kernel::Type::floating(kernel::FloatFormat::Binary32);
            case 64:
                return kernel::Type::floating(kernel::FloatFormat::Binary64);
            default:
                return std::nullopt;
        }
    }
    if (type.is_integer()) {
        const auto& integer = type.integer_type();
        if (integer.width == 0 || integer.width > 64)
            return std::nullopt;
        return kernel::Type::integer(integer.width,
                                     integer.is_signed ? kernel::Signedness::Signed : kernel::Signedness::Unsigned);
    }
    return std::nullopt;
}

class Lowering {
    struct Binder {
        kernel::Type type;
        bool natural;
    };
    using Scope = std::vector<Binder>;
    using P = kernel::Proposition;
    using T = kernel::Term;
    using Op = kernel::PrimOp;
    using Int = kernel::IntType;
    using Binary = vir::BinaryOp;
    using Form = P (*)(P, P);
    struct Formula {
        P tree;
        std::size_t nodes;
    };
    using Maybe = std::optional<Formula>;
    struct Value {
        T tree;
        std::size_t nodes;
        std::vector<Formula> conditions;
    };
    struct Specification {
        Formula stated;
        Maybe required;
        Formula truth;
    };
    enum class Junction : std::uint8_t { And, Or, Implies, Equivalent };

  public:
    explicit Lowering(const std::vector<vir::RefinementDeclaration>& families) : families_(families) {}

    // `memberships` are the dependent parameters' own, in parameter order
    // (SPEC.md DEP-006, DEP-007).
    std::optional<P> declaration(const vir::Expr& conclusion, const std::optional<vir::Expr>& premise,
                                 const std::vector<vir::Parameter>& parameters,
                                 const std::vector<vir::Expr>& memberships) {
        Scope scope;
        if (parameters.size() > 512)
            return std::nullopt;
        for (const auto& parameter : parameters) {
            auto type = scalar_type(parameter.type);
            if (!type)
                return std::nullopt;
            scope.push_back({*type, natural_type(parameter.type)});
        }
        auto body = proposition(conclusion, scope, 0);
        if (!body)
            return std::nullopt;
        if (premise) {
            auto before = proposition(*premise, scope, 0);
            if (!before)
                return std::nullopt;
            body->stated = joined(before->stated, body->stated, P::implication);
        }
        // Each membership is supposed before the declaration's own premise, and
        // its index is required to be defined rather than supposed to be.
        for (const auto& membership : std::views::reverse(memberships)) {
            auto member = proposition(membership, scope, 0);
            if (!member)
                return std::nullopt;
            body->stated = requiring(member->required, joined(member->truth, body->stated, P::implication));
        }
        auto ranged = close_memberships(std::move(body->stated), scope, 0, true);
        if (!charge(scope.size()))
            return std::nullopt;
        P goal = std::move(ranged.tree);
        for (auto& i : std::views::reverse(scope))
            goal = P::for_all(i.type, std::move(goal));
        if (exhausted_)
            return std::nullopt;
        return goal;
    }

  private:
    const std::vector<vir::RefinementDeclaration>& families_;

    // Account for copies caused by guards, short-circuit requirements and
    // equivalences as well as input nodes. Refuse before constructing an
    // over-budget expansion; the placeholder is never used as a claim.
    std::size_t remaining_ = std::size_t{1} << 18;
    bool exhausted_ = false;
    bool charge(std::size_t nodes) {
        if (exhausted_ || nodes > remaining_) {
            exhausted_ = true;
            return false;
        }
        remaining_ -= nodes;
        return true;
    }
    bool spend(unsigned depth) {
        return depth <= 128 && charge(1);
    }
    Formula joined(const Formula& left, const Formula& right, Form form) {
        const auto nodes = left.nodes + right.nodes + 1;
        if (!charge(nodes))
            return {P::falsity(), 1};
        return {form(left.tree, right.tree), nodes};
    }
    Maybe conjoined(const Maybe& left, const Maybe& right) {
        if (!left)
            return right;
        if (!right)
            return left;
        return joined(*left, *right, P::conjunction);
    }
    Formula requiring(const Maybe& requirement, const Formula& truth) {
        if (!requirement)
            return truth;
        return joined(*requirement, truth, P::conjunction);
    }
    Formula predicate(const T& t, std::size_t nodes, bool positive) {
        if (!charge(nodes + 3))
            return {P::falsity(), 1};
        return {kernel::predicate(t, positive), nodes + 3};
    }
    Formula test(Op op, Int type, const T& l, const T& r, std::size_t nodes) {
        if (!charge(nodes + 4))
            return {P::falsity(), 1};
        return {kernel::predicate(T::primitive(op, type, {l, r}), true), nodes + 4};
    }
    Formula natural_member(const T& value, std::size_t nodes) {
        return test(Op::LessEqual, kernel::kMathInteger, T::literal(kernel::kMathInteger, 0), value, nodes + 1);
    }
    Formula close_memberships(Formula body, const Scope& scope, std::size_t first, bool universal) {
        // All range premises/conjuncts are inside the complete binder group,
        // with indices counted from the innermost binder. In particular an
        // existential has a membership conjunct, never an implication.
        for (std::size_t i = scope.size(); i > first; --i) {
            if (!scope[i - 1].natural)
                continue;
            const auto term = T::variable(kernel::VarIndex{static_cast<std::uint32_t>(scope.size() - i)});
            body = joined(natural_member(term, 1), body, universal ? P::implication : P::conjunction);
            if (exhausted_)
                break;
        }
        return body;
    }
    static void append(std::vector<Formula>& into, std::vector<Formula> other) {
        into.insert(into.end(), std::make_move_iterator(other.begin()), std::make_move_iterator(other.end()));
    }
    void guard(Value& arm, const Value& selector, bool selected) {
        if (arm.conditions.empty())
            return;
        const Formula condition = predicate(selector.tree, selector.nodes, selected);
        for (auto& required : arm.conditions) {
            required = joined(condition, required, P::implication);
            if (exhausted_)
                return;
        }
    }
    static bool evident(const P& p) {
        // Independent implementation of the compiler's convention for
        // dropping tautological definedness conditions. Empty context: a
        // definition/application is not assumed to be normalized here.
        if (const auto* eq = std::get_if<kernel::Eq>(&p.node)) {
            const kernel::Context context;
            const auto l = kernel::normalize(context, eq->lhs);
            const auto r = kernel::normalize(context, eq->rhs);
            return l && r && *l == *r;
        }
        if (const auto* both = std::get_if<kernel::And>(&p.node))
            return evident(*both->left) && evident(*both->right);
        if (const auto* implies = std::get_if<kernel::Implies>(&p.node))
            return evident(*implies->conclusion);
        return false;
    }
    Maybe requirement(const std::vector<Formula>& conditions) {
        Maybe result;
        std::vector<const P*> seen;
        for (const auto& condition : conditions) {
            if (exhausted_)
                return std::nullopt;
            if (evident(condition.tree) || std::ranges::any_of(seen, [&](const P* p) { return *p == condition.tree; }))
                continue;
            seen.push_back(&condition.tree);
            result = result ? Maybe{joined(*result, condition, P::conjunction)} : Maybe{condition};
        }
        return result;
    }
    std::optional<Specification> leaf(Formula truth, const std::vector<Formula>& conditions) {
        auto required = requirement(conditions);
        auto stated = requiring(required, truth);
        if (exhausted_)
            return std::nullopt;
        return Specification{std::move(stated), std::move(required), std::move(truth)};
    }
    static std::optional<Op> comparison(Binary op) {
        switch (op) {
            case Binary::Equal:
                return Op::Equal;
            case Binary::NotEqual:
                return Op::NotEqual;
            case Binary::Less:
                return Op::Less;
            case Binary::LessEqual:
                return Op::LessEqual;
            case Binary::Greater:
                return Op::Greater;
            case Binary::GreaterEqual:
                return Op::GreaterEqual;
            default:
                return std::nullopt;
        }
    }
    static std::optional<Op> arithmetic(Binary op) {
        switch (op) {
            case Binary::Add:
            case Binary::AddWrapping:
                return Op::AddWrap;
            case Binary::Sub:
            case Binary::SubWrapping:
                return Op::SubWrap;
            case Binary::Mul:
            case Binary::MulWrapping:
                return Op::MulWrap;
            case Binary::Div:
                return Op::Quotient;
            case Binary::Rem:
                return Op::Remainder;
            default:
                return std::nullopt;
        }
    }
    static std::optional<Op> overflow_test(Binary op) {
        switch (op) {
            case Binary::AddOverflows:
                return Op::AddFits;
            case Binary::SubOverflows:
                return Op::SubFits;
            case Binary::MulOverflows:
                return Op::MulFits;
            default:
                return std::nullopt;
        }
    }
    std::optional<Value> shifted_value(const vir::Expr& expression, const vir::Binary& operation, const Scope& scope,
                                       unsigned depth, Int integer) {
        const auto& a = operation.operands[0];
        const auto& b = operation.operands[1];
        const auto source = scalar_type(a.type), count_type = scalar_type(b.type);
        if (!source || !count_type || !source->is_integer() || !count_type->is_integer() ||
            !kernel::is_machine(integer) || source->integer_type() != integer ||
            !kernel::is_machine(count_type->integer_type()) || integer.width < 2 || expression.type.is_boolean() ||
            a.type.is_boolean() || b.type.is_boolean())
            return std::nullopt;
        auto x = value(a, scope, depth + 1), count = value(b, scope, depth + 1);
        if (!x || !count)
            return std::nullopt;
        const Int ct = count_type->integer_type();
        const bool left = operation.op == Binary::ShiftLeft;
        const bool signed_type = integer.signedness == kernel::Signedness::Signed;
        // Bound both the result and the duplicated selector/overflow trees.
        const auto expansion = (std::size_t{integer.width} + 2) * (count->nodes + 8) * 4 + 8 * (x->nodes + 8);
        if (!charge(expansion))
            return std::nullopt;
        append(x->conditions, std::move(count->conditions));
        Maybe range;
        if (ct.signedness == kernel::Signedness::Signed)
            range = test(Op::LessEqual, ct, T::literal(ct, 0), count->tree, count->nodes + 1);
        if (kernel::maximum_value(ct) >= integer.width)
            range = conjoined(range, test(Op::Less, ct, count->tree, T::literal(ct, integer.width), count->nodes + 1));
        if (!range)
            range = test(Op::Equal, ct, T::literal(ct, 0), T::literal(ct, 0), 2);
        x->conditions.push_back(std::move(*range));
        if (signed_type && !operation.every_operand) {
            x->conditions.push_back(test(Op::LessEqual, integer, T::literal(integer, 0), x->tree, x->nodes + 1));
            if (left) {
                auto bound = coverage_bits::by_count(integer, ct, count->tree, integer.width, [&](std::uint16_t n) {
                    return T::literal(integer, kernel::maximum_value(integer) >> n);
                });
                x->conditions.push_back(test(Op::LessEqual, integer, x->tree, bound, expansion));
            }
        }
        if (exhausted_)
            return std::nullopt;
        return Value{coverage_bits::shift(left, operation.every_operand, integer, x->tree, ct, count->tree), expansion,
                     std::move(x->conditions)};
    }
    // Floating scalar specifications are reconstructed without calling
    // lower_floating(), floating_definedness() or floating_condition(). The
    // canonical shape matters: classification guards are boolean Select
    // terms, not equivalent but differently shaped propositions.
    using FOp = kernel::FloatOp;
    using Fmt = kernel::FloatFormat;
    using Floating = vir::Floating::Op;
    static Fmt format_of(const kernel::Type& type) {
        return std::get<kernel::FloatType>(type.node).format;
    }
    static T bit(bool value) {
        return T::literal(kernel::kBoolean, value ? 1 : 0);
    }
    static T choose(T condition, T yes, T no) {
        return T::primitive(Op::Select, kernel::kBoolean, {std::move(condition), std::move(yes), std::move(no)});
    }
    static T classify(FOp op, const kernel::Type& type, const T& value) {
        return T::float_primitive(op, type, {value});
    }
    static T fcompare(FOp op, const kernel::Type& type, T l, T r) {
        return T::float_primitive(op, type, {std::move(l), std::move(r)});
    }
    static T float_power(Fmt fmt, bool negative, unsigned exponent, bool plus_one) {
        const bool single = fmt == Fmt::Binary32;
        const unsigned fraction = single ? 23u : 52u;
        const std::uint64_t bias = single ? 127u : 1023u;
        std::uint64_t encoded = (bias + exponent) << fraction;
        // The modeled machine widths are 1..64. Only an exactly
        // representable 2^exponent + 1 is requested by the caller.
        if (plus_one && exponent != 0 && exponent <= fraction)
            encoded |= std::uint64_t{1} << (fraction - exponent);
        if (negative)
            encoded |= std::uint64_t{1} << (single ? 31u : 63u);
        return T::float_literal(fmt, encoded);
    }
    static T inherited_classification(FOp op, const kernel::Type& result_type, const T& result,
                                      const std::vector<kernel::Type>& types, const std::vector<T>& operands) {
        T permitted = bit(false);
        for (std::size_t i = operands.size(); i != 0; --i)
            permitted = choose(classify(op, types[i - 1], operands[i - 1]), bit(true), std::move(permitted));
        return choose(classify(op, result_type, result), std::move(permitted), bit(true));
    }
    std::optional<Value> floating_value(const vir::Expr& expression, const vir::Floating& node,
                                        const kernel::Type& result_type, const Scope& scope, unsigned depth) {
        if (node.op == Floating::Literal) {
            if (!result_type.is_float() || !node.operands.empty())
                return std::nullopt;
            return Value{T::float_literal(format_of(result_type), node.bits), 1, {}};
        }
        if (node.operands.empty() || node.operands.size() > 2)
            return std::nullopt;
        std::vector<kernel::Type> types;
        std::vector<T> operands;
        std::vector<Formula> conditions;
        std::size_t nodes = 1;
        for (const auto& operand : node.operands) {
            auto type = scalar_type(operand.type);
            auto term = value(operand, scope, depth + 1);
            if (!type || !term)
                return std::nullopt;
            nodes += term->nodes;
            types.push_back(std::move(*type));
            operands.push_back(std::move(term->tree));
            append(conditions, std::move(term->conditions));
        }
        // Upper-bound all copies made by range, divisor and truncation
        // guards before constructing any of those trees. The largest guard
        // restates the operation twice and its operands twice.
        const auto bound = 16 * nodes + 128;
        if (!charge(bound))
            return std::nullopt;
        const auto unary = types.size() == 1;
        const auto same_float = types.size() == 2 && types.front().is_float() && types[0] == types[1];
        const auto& input = types.front();
        std::optional<FOp> operation;
        bool range = false, reversed = false, negated = false, divisor = false, truncates = false;
        kernel::Type annotation = result_type;
        switch (node.op) {
            case Floating::Literal:
                return std::nullopt;
            case Floating::Add:
            case Floating::Sub:
            case Floating::Mul:
            case Floating::Div:
                if (!same_float || input != result_type)
                    return std::nullopt;
                operation = node.op == Floating::Add   ? FOp::FAdd
                            : node.op == Floating::Sub ? FOp::FSub
                            : node.op == Floating::Mul ? FOp::FMul
                                                       : FOp::FDiv;
                range = true;
                divisor = node.op == Floating::Div;
                break;
            case Floating::Neg:
                if (!unary || !input.is_float() || input != result_type)
                    return std::nullopt;
                operation = FOp::FNeg;
                range = true;
                break;
            case Floating::Equal:
            case Floating::NotEqual:
            case Floating::Less:
            case Floating::LessEqual:
            case Floating::Greater:
            case Floating::GreaterEqual:
                if (!same_float || !expression.type.is_boolean())
                    return std::nullopt;
                annotation = input;
                if (node.op == Floating::Equal || node.op == Floating::NotEqual)
                    operation = FOp::FEq;
                else if (node.op == Floating::Less || node.op == Floating::Greater)
                    operation = FOp::FLt;
                else
                    operation = FOp::FLe;
                reversed = node.op == Floating::Greater || node.op == Floating::GreaterEqual;
                negated = node.op == Floating::NotEqual;
                break;
            case Floating::FromInteger:
                if (!unary || !result_type.is_float() || !input.is_integer() ||
                    !kernel::is_machine(input.integer_type()))
                    return std::nullopt;
                operation = FOp::FOfInt;
                break;
            case Floating::Truncate:
                if (!unary || !input.is_float() || !result_type.is_integer() || expression.type.is_boolean() ||
                    !kernel::is_machine(result_type.integer_type()))
                    return std::nullopt;
                operation = FOp::FTrunc;
                truncates = true;
                break;
            case Floating::Convert:
                if (!unary || !input.is_float() || !result_type.is_float() || input == result_type)
                    return std::nullopt;
                operation = FOp::FConvert;
                range = format_of(input) == Fmt::Binary64 && format_of(result_type) == Fmt::Binary32;
                break;
        }
        if (!operation)
            return std::nullopt;
        auto args = operands;
        if (reversed)
            std::swap(args[0], args[1]);
        T result = T::float_primitive(*operation, annotation, std::move(args));
        if (negated) {
            result = T::primitive(Op::Not, kernel::kBoolean, {std::move(result)});
            ++nodes;
        }
        if (divisor) {
            const T nonzero = fcompare(FOp::FEq, input, operands[1], T::float_literal(format_of(input), 0));
            conditions.push_back(predicate(nonzero, nodes + 2, false));
        }
        if (range) {
            auto infinite = inherited_classification(FOp::IsInf, result_type, result, types, operands);
            auto invalid = inherited_classification(FOp::IsNan, result_type, result, types, operands);
            conditions.push_back(predicate(choose(std::move(infinite), std::move(invalid), bit(false)), bound, true));
        }
        if (truncates) {
            const Int integer = result_type.integer_type();
            const Fmt fmt = format_of(input);
            const unsigned precision = fmt == Fmt::Binary32 ? 24u : 53u;
            const bool sign = integer.signedness == kernel::Signedness::Signed;
            const unsigned top = sign ? integer.width - 1u : integer.width;
            const T& operand = operands.front();
            T upper = fcompare(FOp::FLt, input, operand, float_power(fmt, false, top, false));
            T lower = !sign ? fcompare(FOp::FLt, input, float_power(fmt, true, 0, false), operand)
                      : integer.width <= precision
                          ? fcompare(FOp::FLt, input, float_power(fmt, true, top, true), operand)
                          : fcompare(FOp::FLe, input, float_power(fmt, true, top, false), operand);
            auto finite = classify(FOp::IsFinite, input, operand);
            conditions.push_back(
                predicate(choose(std::move(finite), choose(std::move(upper), std::move(lower), bit(false)), bit(false)),
                          bound, true));
        }
        if (exhausted_)
            return std::nullopt;
        return Value{std::move(result), nodes, std::move(conditions)};
    }

    std::optional<Value> value(const vir::Expr& expression, const Scope& scope, unsigned depth) {
        if (!spend(depth))
            return std::nullopt;
        const auto type = scalar_type(expression.type);
        if (!type)
            return std::nullopt;
        if (const auto* ref = std::get_if<vir::ParameterRef>(&expression.node)) {
            if (ref->parameter >= scope.size() || scope[ref->parameter].type != *type ||
                scope[ref->parameter].natural != natural_type(expression.type))
                return std::nullopt;
            return Value{
                T::variable(kernel::VarIndex{static_cast<std::uint32_t>(scope.size() - 1 - ref->parameter)}), 1, {}};
        }
        if (const auto* floating = std::get_if<vir::Floating>(&expression.node))
            return floating_value(expression, *floating, *type, scope, depth);
        if (!type->is_integer())
            return std::nullopt;
        const Int integer = type->integer_type();
        if (const auto* literal = std::get_if<vir::IntLiteral>(&expression.node)) {
            kernel::Wide number = literal->value;
            if (integer.width == 64 && integer.signedness == kernel::Signedness::Unsigned)
                number = static_cast<kernel::Wide>(static_cast<std::uint64_t>(literal->value));
            if (!kernel::is_representable(integer, number) || (natural_type(expression.type) && number < 0))
                return std::nullopt;
            return Value{T::literal(integer, number), 1, {}};
        }
        if (const auto* neg = std::get_if<vir::Negation>(&expression.node)) {
            if (neg->operands.size() != 1 || !expression.type.is_boolean() || !neg->operands[0].type.is_boolean())
                return std::nullopt;
            auto x = value(neg->operands[0], scope, depth + 1);
            if (!x || !charge(x->nodes + 1))
                return std::nullopt;
            x->tree = T::primitive(Op::Not, kernel::kBoolean, {std::move(x->tree)});
            ++x->nodes;
            return x;
        }
        if (const auto* minus = std::get_if<vir::Minus>(&expression.node)) {
            if (minus->operands.size() != 1 || expression.type.is_boolean() || natural_type(expression.type) ||
                scalar_type(minus->operands[0].type) != type)
                return std::nullopt;
            auto x = value(minus->operands[0], scope, depth + 1);
            if (!x || !charge(x->nodes + 2))
                return std::nullopt;
            auto zero = T::literal(integer, 0);
            if (integer.width != 0 && integer.signedness == kernel::Signedness::Signed)
                x->conditions.push_back(test(Op::SubFits, integer, zero, x->tree, x->nodes + 1));
            x->tree = T::primitive(Op::SubWrap, integer, {std::move(zero), std::move(x->tree)});
            x->nodes += 2;
            if (exhausted_)
                return std::nullopt;
            return x;
        }
        if (const auto* conversion = std::get_if<vir::Conversion>(&expression.node)) {
            if (conversion->operands.size() != 1 || expression.type.is_boolean())
                return std::nullopt;
            const auto& operand = conversion->operands[0];
            const auto from = scalar_type(operand.type);
            if (!from || !from->is_integer())
                return std::nullopt;
            auto x = value(operand, scope, depth + 1);
            if (!x || !charge(x->nodes + 1))
                return std::nullopt;
            if (operand.type.is_integer() && !operand.type.is_domain() && !expression.type.is_domain() &&
                (conversion->stored || conversion->enumerated || integer.signedness == kernel::Signedness::Signed)) {
                const Int source = from->integer_type();
                Maybe bounds;
                if (kernel::minimum_value(source) < kernel::minimum_value(integer))
                    bounds = test(Op::LessEqual, source, T::literal(source, kernel::minimum_value(integer)), x->tree,
                                  x->nodes + 1);
                if (kernel::maximum_value(source) > kernel::maximum_value(integer)) {
                    const auto upper = test(Op::LessEqual, source, x->tree,
                                            T::literal(source, kernel::maximum_value(integer)), x->nodes + 1);
                    bounds = conjoined(bounds, upper);
                }
                if (bounds)
                    x->conditions.push_back(std::move(*bounds));
            }
            if (natural_type(expression.type) && !natural_type(operand.type)) {
                // The nonnegativity test is at the source's type, even if
                // this conversion changes its machine representation.
                const Int source = from->integer_type();
                x->conditions.push_back(test(Op::LessEqual, source, T::literal(source, 0), x->tree, x->nodes + 1));
            }
            x->tree = T::primitive(Op::Convert, integer, {std::move(x->tree)});
            ++x->nodes;
            if (exhausted_)
                return std::nullopt;
            return x;
        }
        if (const auto* branch = std::get_if<vir::Conditional>(&expression.node)) {
            if (branch->operands.size() != 3 || !branch->operands[0].type.is_boolean() ||
                scalar_type(branch->operands[1].type) != type || scalar_type(branch->operands[2].type) != type)
                return std::nullopt;
            auto c = value(branch->operands[0], scope, depth + 1);
            auto t = value(branch->operands[1], scope, depth + 1);
            auto f = value(branch->operands[2], scope, depth + 1);
            if (!c || !t || !f)
                return std::nullopt;
            guard(*t, *c, true);
            guard(*f, *c, false);
            const auto nodes = c->nodes + t->nodes + f->nodes + 1;
            if (!charge(nodes))
                return std::nullopt;
            append(c->conditions, std::move(t->conditions));
            append(c->conditions, std::move(f->conditions));
            return Value{
                T::primitive(Op::Select, integer, {std::move(c->tree), std::move(t->tree), std::move(f->tree)}), nodes,
                std::move(c->conditions)};
        }
        const auto* binary = std::get_if<vir::Binary>(&expression.node);
        if (!binary || binary->operands.size() != 2)
            return std::nullopt;
        if (binary->op == Binary::ShiftLeft || binary->op == Binary::ShiftRight)
            return shifted_value(expression, *binary, scope, depth, integer);
        const auto input = scalar_type(binary->operands[0].type);
        if (!input || input != scalar_type(binary->operands[1].type) || !input->is_integer())
            return std::nullopt;
        auto l = value(binary->operands[0], scope, depth + 1);
        auto r = value(binary->operands[1], scope, depth + 1);
        if (!l || !r)
            return std::nullopt;
        const Int operand = input->integer_type();
        const auto nodes = l->nodes + r->nodes + 1;
        if (!charge(nodes + 2))
            return std::nullopt;
        if (binary->op == Binary::And || binary->op == Binary::Or) {
            if (!expression.type.is_boolean() || !binary->operands[0].type.is_boolean() ||
                !binary->operands[1].type.is_boolean())
                return std::nullopt;
            const bool both = binary->op == Binary::And;
            guard(*r, *l, both);
            if (exhausted_)
                return std::nullopt;
            append(l->conditions, std::move(r->conditions));
            auto fixed = T::literal(kernel::kBoolean, both ? 0 : 1);
            return Value{
                T::primitive(Op::Select, kernel::kBoolean, {l->tree, both ? r->tree : fixed, both ? fixed : r->tree}),
                nodes + 1, std::move(l->conditions)};
        }
        append(l->conditions, std::move(r->conditions));
        if (const auto cmp = comparison(binary->op)) {
            if (!expression.type.is_boolean())
                return std::nullopt;
            return Value{T::primitive(*cmp, operand, {std::move(l->tree), std::move(r->tree)}), nodes,
                         std::move(l->conditions)};
        }
        if (const auto fits = overflow_test(binary->op)) {
            if (!expression.type.is_boolean() || operand.width == 0 || binary->operands[0].type.is_boolean() ||
                binary->operands[1].type.is_boolean())
                return std::nullopt;
            return Value{T::primitive(Op::Not, kernel::kBoolean,
                                      {T::primitive(*fits, operand, {std::move(l->tree), std::move(r->tree)})}),
                         nodes + 1, std::move(l->conditions)};
        }
        if (binary->op == Binary::BitAnd || binary->op == Binary::BitOr || binary->op == Binary::BitXor) {
            if (input != type || !kernel::is_machine(integer) || expression.type.is_boolean() ||
                binary->operands[0].type.is_boolean() || binary->operands[1].type.is_boolean())
                return std::nullopt;
            const auto expansion = (std::size_t{integer.width} + 2) * (nodes + 20);
            if (!charge(expansion))
                return std::nullopt;
            return Value{coverage_bits::bitwise(binary->op, integer, l->tree, r->tree), expansion,
                         std::move(l->conditions)};
        }
        const auto op = arithmetic(binary->op);
        if (!op || input != type || expression.type.is_boolean() || binary->operands[0].type.is_boolean() ||
            binary->operands[1].type.is_boolean())
            return std::nullopt;
        const bool signed_type = integer.width != 0 && integer.signedness == kernel::Signedness::Signed;
        if (signed_type && (binary->op == Binary::Add || binary->op == Binary::Sub || binary->op == Binary::Mul)) {
            const Op fits = binary->op == Binary::Add   ? Op::AddFits
                            : binary->op == Binary::Sub ? Op::SubFits
                                                        : Op::MulFits;
            l->conditions.push_back(test(fits, integer, l->tree, r->tree, nodes));
        }
        if (natural_type(expression.type) && binary->op == Binary::Sub)
            l->conditions.push_back(test(Op::LessEqual, integer, r->tree, l->tree, nodes));
        if (binary->op == Binary::Div || binary->op == Binary::Rem) {
            l->conditions.push_back(test(Op::NotEqual, integer, r->tree, T::literal(integer, 0), r->nodes + 1));
            if (signed_type) {
                const auto minimum = test(Op::Equal, integer, l->tree,
                                          T::literal(integer, kernel::minimum_value(integer)), l->nodes + 1);
                const auto not_minus_one = test(Op::NotEqual, integer, r->tree, T::literal(integer, -1), r->nodes + 1);
                l->conditions.push_back(joined(minimum, not_minus_one, P::implication));
            }
        }
        if (exhausted_)
            return std::nullopt;
        return Value{T::primitive(*op, integer, {std::move(l->tree), std::move(r->tree)}), nodes,
                     std::move(l->conditions)};
    }

    std::optional<Specification> combine(Junction junction, const Specification& l, Specification r) {
        Maybe required;
        Formula truth{P::falsity(), 1};
        Formula stated{P::falsity(), 1};
        if (junction == Junction::Equivalent) {
            required = conjoined(l.required, r.required);
            auto forward = joined(l.truth, r.truth, P::implication);
            auto reverse = joined(r.truth, l.truth, P::implication);
            truth = joined(forward, reverse, P::conjunction);
            stated = requiring(required, truth);
        } else {
            const Form form = junction == Junction::And  ? P::conjunction
                              : junction == Junction::Or ? P::disjunction
                                                         : P::implication;
            const Form select = junction == Junction::Or ? P::disjunction : P::implication;
            const Maybe selected = r.required ? Maybe{joined(l.truth, *r.required, select)} : std::nullopt;
            required = conjoined(l.required, selected);
            truth = joined(l.truth, r.truth, form);
            stated = junction == Junction::And ? joined(l.stated, r.stated, form)
                                               : requiring(l.required, joined(l.truth, r.stated, form));
        }
        if (exhausted_)
            return std::nullopt;
        return Specification{std::move(stated), std::move(required), std::move(truth)};
    }
    // The predicate of an indexed family at its applied indices and value, read
    // from the family's own declaration.
    std::optional<Specification> family_membership(const vir::Call& applied, const Scope& scope, unsigned depth) {
        const auto named = [&](const vir::RefinementDeclaration& family) {
            return family.identity == *applied.formal_membership;
        };
        const auto family = std::ranges::find_if(families_, named);
        if (applied.dependent_equality || family == families_.end() ||
            std::find_if(std::next(family), families_.end(), named) != families_.end() ||
            applied.arguments.size() != family->indices.size() + 1)
            return std::nullopt;
        Scope own;
        for (std::size_t i = 0; i < applied.arguments.size(); ++i) {
            const auto& declared = i < family->indices.size() ? family->indices[i].type : family->base;
            const auto type = scalar_type(declared);
            if (!type || scalar_type(applied.arguments[i].type) != type ||
                natural_type(applied.arguments[i].type) != natural_type(declared))
                return std::nullopt;
            own.push_back({*type, natural_type(declared)});
        }
        Maybe required;
        std::vector<Value> arguments;
        std::size_t nodes = 1;
        for (const auto& written : applied.arguments) {
            auto argument = value(written, scope, depth + 1);
            if (!argument)
                return std::nullopt;
            required = conjoined(required, requirement(argument->conditions));
            nodes += argument->nodes;
            arguments.push_back(std::move(*argument));
        }
        for (std::size_t i = 0; i < family->indices.size(); ++i)
            if (own[i].natural)
                required = conjoined(required, natural_member(arguments[i].tree, arguments[i].nodes));
        auto predicate = proposition(family->predicate, own, depth + 1);
        if (!predicate)
            return std::nullopt;
        Formula truth = std::move(predicate->stated);
        if (own.back().natural)
            truth = joined(natural_member(T::variable(kernel::VarIndex{0}), 1), truth, P::conjunction);
        if (exhausted_ || truth.nodes > remaining_ / nodes || !charge(truth.nodes * nodes))
            return std::nullopt;
        for (const auto& binder : std::views::reverse(own))
            truth.tree = P::for_all(binder.type, std::move(truth.tree));
        for (const auto& argument : arguments)
            truth.tree = kernel::instantiate(*std::get<kernel::Forall>(truth.tree.node).body, argument.tree);
        truth.nodes *= nodes;
        auto stated = requiring(required, truth);
        if (exhausted_)
            return std::nullopt;
        return Specification{std::move(stated), std::move(required), std::move(truth)};
    }
    std::optional<Specification> proposition(const vir::Expr& expression, const Scope& scope, unsigned depth) {
        if (!spend(depth))
            return std::nullopt;
        if (const auto* applied = std::get_if<vir::Call>(&expression.node);
            applied != nullptr && applied->formal_membership && expression.type.is_proposition())
            return family_membership(*applied, scope, depth);
        const auto join = [&](const std::vector<vir::Expr>& operands, Junction form) -> std::optional<Specification> {
            if (operands.size() != 2)
                return std::nullopt;
            auto l = proposition(operands[0], scope, depth + 1);
            auto r = proposition(operands[1], scope, depth + 1);
            if (!l || !r)
                return std::nullopt;
            return combine(form, *l, std::move(*r));
        };
        const auto quantifier = [&](const auto& q, bool universal) -> std::optional<Specification> {
            if (!expression.type.is_proposition() || q.body.size() != 1 || q.binders.empty() ||
                q.binders.size() > 512 - scope.size())
                return std::nullopt;
            auto next = scope;
            for (const auto& t : q.binders) {
                auto lowered = scalar_type(t);
                if (!lowered)
                    return std::nullopt;
                next.push_back({*lowered, natural_type(t)});
            }
            auto body = proposition(q.body[0], next, depth + 1);
            if (!body)
                return std::nullopt;
            const auto bind_as = [&](Formula p, bool every) {
                p = close_memberships(std::move(p), next, scope.size(), every);
                if (!charge(p.nodes + q.binders.size()))
                    return Formula{P::falsity(), 1};
                for (std::size_t i = next.size(); i > scope.size(); --i)
                    p.tree = every ? P::for_all(next[i - 1].type, std::move(p.tree))
                                   : P::exists(next[i - 1].type, std::move(p.tree));
                p.nodes += q.binders.size();
                return p;
            };
            const auto bind = [&](Formula p) {
                return bind_as(std::move(p), universal);
            };
            body->stated = bind(std::move(body->stated));
            // An existential requires its body defined at some value of its
            // binders; where a binder is no integer, at every value or at some
            // value (SPEC.md SPECEXPR-002, SPECEXPR-008).
            bool named = true;
            for (std::size_t i = scope.size(); i < next.size(); ++i)
                named = named && next[i].type.is_integer();
            if (body->required)
                body->required = universal || named
                                     ? bind(std::move(*body->required))
                                     : joined(bind_as(*body->required, true), bind(*body->required), P::disjunction);
            body->truth = universal ? bind(std::move(body->truth)) : body->stated;
            if (exhausted_)
                return std::nullopt;
            return body;
        };
        if (const auto* all = std::get_if<vir::Universal>(&expression.node))
            return quantifier(*all, true);
        if (const auto* some = std::get_if<vir::Existential>(&expression.node))
            return quantifier(*some, false);
        if (const auto* implies = std::get_if<vir::Implication>(&expression.node)) {
            if (!expression.type.is_proposition())
                return std::nullopt;
            return join(implies->operands, Junction::Implies);
        }
        if (const auto* connective = std::get_if<vir::Connective>(&expression.node)) {
            if (!expression.type.is_proposition())
                return std::nullopt;
            switch (connective->kind) {
                case vir::Connective::Kind::Conjunction:
                    return join(connective->operands, Junction::And);
                case vir::Connective::Kind::Disjunction:
                    return join(connective->operands, Junction::Or);
                case vir::Connective::Kind::Equivalence:
                    return join(connective->operands, Junction::Equivalent);
            }
            return std::nullopt;
        }
        if (const auto* equal = std::get_if<vir::FormalEquality>(&expression.node)) {
            auto type = scalar_type(equal->operand_type);
            if (!expression.type.is_proposition() || !type || equal->operands.size() != 2 ||
                equal->operands[0].type != equal->operand_type || equal->operands[1].type != equal->operand_type)
                return std::nullopt;
            auto l = value(equal->operands[0], scope, depth + 1);
            auto r = value(equal->operands[1], scope, depth + 1);
            if (!l || !r || !charge(l->nodes + r->nodes + 1))
                return std::nullopt;
            append(l->conditions, std::move(r->conditions));
            // Each side is owed to be a value of the type the equality names.
            if (natural_type(equal->operand_type))
                l->conditions.push_back(
                    joined(natural_member(l->tree, l->nodes), natural_member(r->tree, r->nodes), P::conjunction));
            return leaf({P::equality(*type, std::move(l->tree), std::move(r->tree)), l->nodes + r->nodes + 1},
                        l->conditions);
        }
        if (const auto* binary = std::get_if<vir::Binary>(&expression.node)) {
            if ((binary->op == Binary::And || binary->op == Binary::Or) && expression.type.is_boolean() &&
                binary->operands.size() == 2 && binary->operands[0].type.is_boolean() &&
                binary->operands[1].type.is_boolean())
                return join(binary->operands, binary->op == Binary::And ? Junction::And : Junction::Or);
        }
        if (!expression.type.is_boolean())
            return std::nullopt;
        auto result = value(expression, scope, depth + 1);
        if (!result)
            return std::nullopt;
        return leaf(predicate(result->tree, result->nodes, true), result->conditions);
    }
};

} // namespace cppl::obligations::detail::coverage_scalar
