#include "cppl/kernel/arithmetic.hpp"

#include "cppl/kernel/context.hpp"
#include "cppl/kernel/term.hpp"
#include "cppl/kernel/types.hpp"

#include <algorithm>
#include <compare>
#include <cstddef>
#include <cstdint>
#include <expected>
#include <iterator>
#include <map>
#include <optional>
#include <string>
#include <type_traits>
#include <utility>
#include <variant>
#include <vector>

namespace cppl::kernel {

namespace {

std::unexpected<CoreError> fail(CoreErrorKind kind, std::string detail) {
    return std::unexpected(CoreError{kind, std::move(detail)});
}

// The two operands of a term, moved into place in the order given. A braced
// list would copy each of them into the vector, since the elements of an
// initializer list are const. The parameters are references, so a call
// evaluates nothing but its argument expressions before the first operand is
// placed.
std::vector<Term> operands_of(Term&& first, Term&& second) {
    std::vector<Term> operands;
    operands.reserve(2);
    operands.push_back(std::move(first));
    operands.push_back(std::move(second));
    return operands;
}

// Machine types only: `@Z` has no width to mask to and no half.
std::uint64_t mask(const IntType& type) {
    return type.width >= 64 ? ~std::uint64_t{0} : (std::uint64_t{1} << type.width) - 1u;
}

// 2^(width-1): the residues above it are the negative ones. A machine notion:
// `@Z` has no residues, and every caller decides it first; width 0 gives 0
// rather than an undefined shift.
std::uint64_t half(const IntType& type) {
    return type.width == 0 ? 0 : std::uint64_t{1} << (type.width - 1u);
}

// A machine coefficient is a residue in 0..2^width-1 <= 2^64-1.
std::uint64_t residue(Wide coefficient) {
    return static_cast<std::uint64_t>(static_cast<WideUnsigned>(coefficient));
}

std::unexpected<CoreError> overflow() {
    return fail(CoreErrorKind::NormalizationBudgetExhausted,
                "an integer of @Z leaves the magnitude 2^127 - 1 the core holds");
}

// Coefficient arithmetic. At a machine type it is the ring of residues modulo
// 2^width, computed in 64 bits and masked, exactly as two's complement
// computes; at `@Z` it is exact, and an integer whose magnitude would leave
// kUnboundedMagnitude rejects rather than wraps (KERNEL.md 14).
std::expected<Wide, CoreError> ring_add(const IntType& type, Wide lhs, Wide rhs) {
    if (is_unbounded(type)) {
        Wide sum = 0;
        if (__builtin_add_overflow(lhs, rhs, &sum) || !is_representable(type, sum)) {
            return overflow();
        }
        return sum;
    }
    return Wide{(residue(lhs) + residue(rhs)) & mask(type)};
}

std::expected<Wide, CoreError> ring_multiply(const IntType& type, Wide lhs, Wide rhs) {
    if (is_unbounded(type)) {
        Wide product = 0;
        if (__builtin_mul_overflow(lhs, rhs, &product) || !is_representable(type, product)) {
            return overflow();
        }
        return product;
    }
    return Wide{(residue(lhs) * residue(rhs)) & mask(type)};
}

// Never overflows: a `@Z` coefficient's magnitude is at most 2^127 - 1.
Wide ring_negate(const IntType& type, Wide coefficient) {
    if (is_unbounded(type)) {
        return -coefficient;
    }
    return Wide{(~residue(coefficient) + 1u) & mask(type)};
}

Wide minus_one(const IntType& type) {
    return is_unbounded(type) ? Wide{-1} : Wide{mask(type)};
}

// The coefficient a literal's value contributes: its residue at a machine type,
// the value itself at `@Z`.
std::expected<Wide, CoreError> coefficient_of(const IntType& type, Wide value) {
    if (is_unbounded(type)) {
        if (!is_representable(type, value)) {
            return overflow();
        }
        return value;
    }
    return Wide{residue(value) & mask(type)};
}

// The integer `value` denotes as a value of `type`: reduced into a machine
// type and read in its range, or itself at `@Z`.
Wide integer_at(const IntType& type, Wide value) {
    if (is_unbounded(type)) {
        return value;
    }
    return value_of(type, Wide{residue(value) & mask(type)});
}

Term literal_of(const IntType& type, Wide coefficient) {
    return Term::literal(type, wrap_into(type, coefficient));
}

// Machine types only.
Wide lowest(const IntType& type) {
    return type.signedness == Signedness::Signed ? -Wide{half(type)} : Wide{0};
}

Wide highest(const IntType& type) {
    return type.signedness == Signedness::Signed ? Wide{half(type)} - 1 : Wide{mask(type)};
}

std::strong_ordering compare_types(const IntType& lhs, const IntType& rhs) {
    if (const auto order = lhs.width <=> rhs.width; std::is_neq(order)) {
        return order;
    }
    return static_cast<std::uint8_t>(lhs.signedness) <=> static_cast<std::uint8_t>(rhs.signedness);
}

std::strong_ordering compare_lists(const std::vector<Term>& lhs, const std::vector<Term>& rhs) {
    const std::size_t common = std::min(lhs.size(), rhs.size());
    for (std::size_t index = 0; index < common; ++index) {
        if (const auto order = compare(lhs[index], rhs[index]); std::is_neq(order)) {
            return order;
        }
    }
    return lhs.size() <=> rhs.size();
}

// Monomials are ordered by degree, then by their factors.
struct FactorOrder {
    bool operator()(const std::vector<Term>& lhs, const std::vector<Term>& rhs) const {
        if (lhs.size() != rhs.size()) {
            return lhs.size() < rhs.size();
        }
        return std::is_lt(compare_lists(lhs, rhs));
    }
};

// A polynomial while it is being built: distinct monomials keyed by their
// factors, so like terms combine as they are added.
struct Work {
    IntType type;
    std::map<std::vector<Term>, Wide, FactorOrder> terms;
    Wide constant = 0;
};

class Reader {
  public:
    Reader(IntType type, const CoreLimits& limits, std::uint64_t& steps)
        : type_(type),
          limits_(limits),
          steps_(steps) {}

    std::expected<Work, CoreError> read(const Term& term, std::uint32_t depth) {
        if (depth > limits_.max_term_depth) {
            return fail(CoreErrorKind::DepthLimitExceeded, "arithmetic nests deeper than the core allows");
        }
        if (auto spent = spend(1); !spent) {
            return std::unexpected(spent.error());
        }

        Work work{type_, {}, 0};
        if (const auto* literal = std::get_if<Literal>(&term.node); literal != nullptr && literal->type == type_) {
            auto constant = coefficient_of(type_, literal->value);
            if (!constant) {
                return std::unexpected(constant.error());
            }
            work.constant = *constant;
            return work;
        }
        if (const auto* primitive = std::get_if<Prim>(&term.node);
            primitive != nullptr && is_arithmetic(primitive->op) && primitive->type == type_ &&
            primitive->arguments.size() == 2) {
            auto lhs = read(primitive->arguments[0], depth + 1);
            if (!lhs) {
                return lhs;
            }
            auto rhs = read(primitive->arguments[1], depth + 1);
            if (!rhs) {
                return rhs;
            }
            // The sums are named before the call that moves one of them: at
            // most one argument expression then does more than name an object,
            // so the order in which the argument expressions are evaluated
            // decides nothing.
            switch (primitive->op) {
                case PrimOp::AddWrap: {
                    Work& into = *lhs;
                    const Work& added = *rhs;
                    return sum(std::move(into), added, Wide{1});
                }
                case PrimOp::SubWrap: {
                    // Subtracting is adding the additive inverse, -1 * rhs.
                    Work& into = *lhs;
                    const Work& added = *rhs;
                    return sum(std::move(into), added, minus_one(type_));
                }
                default:
                    return product(*lhs, *rhs);
            }
        }
        // Anything else of this type is opaque: a factor of degree one.
        // One copy of the term. A braced list would make two: one into the
        // list and one out of it.
        std::vector<Term> factor;
        factor.reserve(1);
        factor.push_back(term);
        work.terms.try_emplace(std::move(factor), Wide{1});
        return work;
    }

    std::expected<Work, CoreError> sum(Work into, const Work& added, Wide scale) {
        for (const auto& [factors, coefficient] : added.terms) {
            auto scaled = ring_multiply(type_, coefficient, scale);
            if (!scaled) {
                return std::unexpected(scaled.error());
            }
            if (auto added_term = accumulate(into, factors, *scaled); !added_term) {
                return std::unexpected(added_term.error());
            }
        }
        auto scaled = ring_multiply(type_, added.constant, scale);
        if (!scaled) {
            return std::unexpected(scaled.error());
        }
        auto constant = ring_add(type_, into.constant, *scaled);
        if (!constant) {
            return std::unexpected(constant.error());
        }
        into.constant = *constant;
        return into;
    }

    std::expected<Work, CoreError> product(const Work& lhs, const Work& rhs) {
        Work result{type_, {}, 0};
        // The rows of each operand where they lie, and its constant as a row
        // without factors. Neither operand changes while the product is made.
        const std::vector<Term> none;
        const auto each = [&none](const Work& work) {
            std::vector<std::pair<const std::vector<Term>*, Wide>> terms;
            terms.reserve(work.terms.size() + 1);
            for (const auto& [factors, coefficient] : work.terms) {
                terms.emplace_back(&factors, coefficient);
            }
            if (work.constant != 0) {
                terms.emplace_back(&none, work.constant);
            }
            return terms;
        };
        const auto left = each(lhs);
        const auto right = each(rhs);
        for (const auto& [left_row, left_coefficient] : left) {
            for (const auto& [right_row, right_coefficient] : right) {
                const std::vector<Term>& left_factors = *left_row;
                const std::vector<Term>& right_factors = *right_row;
                if (auto spent = spend(1); !spent) {
                    return std::unexpected(spent.error());
                }
                if (left_factors.size() + right_factors.size() > limits_.max_monomial_degree) {
                    return fail(CoreErrorKind::NormalizationBudgetExhausted,
                                "a monomial has more than " + std::to_string(limits_.max_monomial_degree) + " factors");
                }
                std::vector<Term> factors;
                factors.reserve(left_factors.size() + right_factors.size());
                std::ranges::merge(left_factors, right_factors, std::back_inserter(factors),
                                   [](const Term& a, const Term& b) { return std::is_lt(compare(a, b)); });
                auto coefficient = ring_multiply(type_, left_coefficient, right_coefficient);
                if (!coefficient) {
                    return std::unexpected(coefficient.error());
                }
                if (auto added = accumulate(result, std::move(factors), *coefficient); !added) {
                    return std::unexpected(added.error());
                }
            }
        }
        return result;
    }

  private:
    std::expected<void, CoreError> spend(std::uint64_t amount) {
        if (steps_ > limits_.max_normalization_steps || amount > limits_.max_normalization_steps - steps_) {
            return fail(CoreErrorKind::NormalizationBudgetExhausted, "normalization exceeded its step budget");
        }
        steps_ += amount;
        return {};
    }

    // `coefficient` is already a coefficient of the type: ring arithmetic
    // produced it. A new row takes the factors as they are given: it copies
    // those of another polynomial and moves those a product has just merged.
    template <class Factors>
    std::expected<void, CoreError> accumulate(Work& into, Factors&& factors, Wide coefficient) {
        if (coefficient == 0) {
            return {};
        }
        if (factors.empty()) {
            auto constant = ring_add(type_, into.constant, coefficient);
            if (!constant) {
                return std::unexpected(constant.error());
            }
            into.constant = *constant;
            return {};
        }
        auto [entry, inserted] = into.terms.try_emplace(std::forward<Factors>(factors), Wide{0});
        auto combined = ring_add(type_, entry->second, coefficient);
        if (!combined) {
            return std::unexpected(combined.error());
        }
        entry->second = *combined;
        if (entry->second == 0) {
            into.terms.erase(entry);
        }
        if (into.terms.size() > limits_.max_polynomial_terms) {
            return fail(CoreErrorKind::NormalizationBudgetExhausted,
                        "a polynomial has more than " + std::to_string(limits_.max_polynomial_terms) + " terms");
        }
        return {};
    }

    IntType type_;
    const CoreLimits& limits_;
    std::uint64_t& steps_;
};

Polynomial finish(const Work& work) {
    Polynomial polynomial{work.type, {}, work.constant};
    polynomial.monomials.reserve(work.terms.size());
    for (const auto& [factors, coefficient] : work.terms) {
        polynomial.monomials.push_back(Monomial{factors, coefficient});
    }
    return polynomial;
}

Polynomial negated(const Polynomial& polynomial) {
    Polynomial result = polynomial;
    for (Monomial& monomial : result.monomials) {
        monomial.coefficient = ring_negate(polynomial.type, monomial.coefficient);
    }
    result.constant = ring_negate(polynomial.type, result.constant);
    return result;
}

Term negate(Term condition) {
    if (const auto* literal = std::get_if<Literal>(&condition.node)) {
        return Term::literal(kBoolean, literal->value == 0 ? 1 : 0);
    }
    if (const auto* primitive = std::get_if<Prim>(&condition.node);
        primitive != nullptr && primitive->op == PrimOp::Not && primitive->arguments.size() == 1) {
        return primitive->arguments[0];
    }
    return Term::primitive(PrimOp::Not, kBoolean, {std::move(condition)});
}

// Canonical `lhs < rhs`. Order is not cancellative under wrapping, so no
// arithmetic is moved across it; it is decided only where the type decides it:
// between literals, between identical terms, and at the bounds of a machine
// type. `@Z` has no bounds, so at `@Z` only the first two fold.
Term less(const IntType& type, Term lhs, Term rhs) {
    const auto* left = std::get_if<Literal>(&lhs.node);
    const auto* right = std::get_if<Literal>(&rhs.node);
    const auto value = [&type](const Literal& literal) {
        return integer_at(type, literal.value);
    };
    if (left != nullptr && right != nullptr) {
        return Term::literal(kBoolean, value(*left) < value(*right) ? 1 : 0);
    }
    if (lhs == rhs) {
        return Term::literal(kBoolean, 0);
    }
    if (is_machine(type) && right != nullptr && value(*right) == lowest(type)) {
        return Term::literal(kBoolean, 0);
    }
    if (is_machine(type) && left != nullptr && value(*left) == highest(type)) {
        return Term::literal(kBoolean, 0);
    }
    return Term::primitive(PrimOp::Less, type, {std::move(lhs), std::move(rhs)});
}

// The value `term` denotes when it is a literal of `type`.
std::optional<Wide> literal_value(const Term& term, const IntType& type) {
    const auto* literal = std::get_if<Literal>(&term.node);
    if (literal == nullptr || !(literal->type == type)) {
        return std::nullopt;
    }
    return integer_at(type, literal->value);
}

// Whether the integer result of `op` on two literals is a value of `type`,
// computed without a bound. An operation too large even for 128 bits is far
// outside every supported type.
Term representability(PrimOp op, const IntType& type, std::vector<Term> operands) {
    const auto lhs = literal_value(operands[0], type);
    const auto rhs = literal_value(operands[1], type);
    // Every sum, difference and product of two integers is a value of `@Z`,
    // however large. Such a term is ill typed and never reaches here from the
    // checker.
    if (lhs && rhs && is_unbounded(type)) {
        return Term::literal(kBoolean, 1);
    }
    if (lhs && rhs) {
        Wide exact = 0;
        bool overflowed = true;
        switch (op) {
            case PrimOp::AddFits:
                overflowed = __builtin_add_overflow(*lhs, *rhs, &exact);
                break;
            case PrimOp::SubFits:
                overflowed = __builtin_sub_overflow(*lhs, *rhs, &exact);
                break;
            default:
                overflowed = __builtin_mul_overflow(*lhs, *rhs, &exact);
                break;
        }
        return Term::literal(kBoolean, !overflowed && is_representable(type, exact) ? 1 : 0);
    }
    // A sum and a product of values do not depend on the order of the values,
    // so their operands are kept in term order and either spelling is one term.
    if (op != PrimOp::SubFits && std::is_lt(compare(operands[1], operands[0]))) {
        std::swap(operands[0], operands[1]);
    }
    return Term::primitive(op, type, std::move(operands));
}

// The value `operand` denotes, reduced into `type`, where it is a literal: into
// a machine type by two's complement, and into `@Z` exactly. The result is a
// value of `type` whenever the literal is a value of its own type; -2^127 is no
// value of `@Z`, and typing refuses its literal wherever it stands.
Term conversion(const IntType& type, Term operand) {
    if (const auto* literal = std::get_if<Literal>(&operand.node); literal != nullptr && is_supported(literal->type)) {
        const Wide value = integer_at(literal->type, literal->value);
        return Term::literal(type, wrap_into(type, value));
    }
    return Term::primitive(PrimOp::Convert, type, {std::move(operand)});
}

} // namespace

std::strong_ordering compare(const Term& lhs, const Term& rhs) {
    if (const auto order = lhs.node.index() <=> rhs.node.index(); std::is_neq(order)) {
        return order;
    }
    return std::visit(
        [&rhs](const auto& left) -> std::strong_ordering {
            using Node = std::decay_t<decltype(left)>;
            const auto& right = std::get<Node>(rhs.node);
            if constexpr (std::is_same_v<Node, Var>) {
                return left.index.value <=> right.index.value;
            } else if constexpr (std::is_same_v<Node, Literal>) {
                if (const auto order = compare_types(left.type, right.type); std::is_neq(order)) {
                    return order;
                }
                return left.value <=> right.value;
            } else if constexpr (std::is_same_v<Node, Call>) {
                if (const auto order = left.callee.value <=> right.callee.value; std::is_neq(order)) {
                    return order;
                }
                return compare_lists(left.arguments, right.arguments);
            } else if constexpr (std::is_same_v<Node, Projection>) {
                if (const auto order = describe(left.domain) <=> describe(right.domain); std::is_neq(order))
                    return order;
                if (const auto order = left.index <=> right.index; std::is_neq(order))
                    return order;
                return compare_lists(left.arguments, right.arguments);
            } else if constexpr (std::is_same_v<Node, Element>) {
                // The index is an argument, so two observations of one array
                // order by their index terms and are equal only when those
                // terms are identical. Nothing here decides whether two
                // different index terms denote the same element.
                if (const auto order = describe(left.domain) <=> describe(right.domain); std::is_neq(order))
                    return order;
                return compare_lists(left.arguments, right.arguments);
            } else if constexpr (std::is_same_v<Node, FloatLiteral>) {
                // (F, b): two literals of a format are one value exactly when
                // their encodings are equal (`decode_inj`).
                if (const auto order = left.format <=> right.format; std::is_neq(order)) {
                    return order;
                }
                return left.bits <=> right.bits;
            } else if constexpr (std::is_same_v<Node, FloatPrim>) {
                if (const auto order = static_cast<std::uint8_t>(left.op) <=> static_cast<std::uint8_t>(right.op);
                    std::is_neq(order)) {
                    return order;
                }
                if (const auto order = describe(left.type) <=> describe(right.type); std::is_neq(order)) {
                    return order;
                }
                return compare_lists(left.arguments, right.arguments);
            } else {
                static_assert(std::is_same_v<Node, Prim>, "every term former is ordered by its own rule");
                if (const auto order = static_cast<std::uint8_t>(left.op) <=> static_cast<std::uint8_t>(right.op);
                    std::is_neq(order)) {
                    return order;
                }
                if (const auto order = compare_types(left.type, right.type); std::is_neq(order)) {
                    return order;
                }
                return compare_lists(left.arguments, right.arguments);
            }
        },
        lhs.node);
}

Wide value_of(const IntType& type, Wide coefficient) {
    if (is_unbounded(type)) {
        return coefficient;
    }
    const std::uint64_t bits = residue(coefficient) & mask(type);
    if (type.signedness == Signedness::Signed && bits >= half(type)) {
        return Wide{bits} - (Wide{1} << type.width);
    }
    return Wide{bits};
}

Wide literal_integer(const Literal& literal) {
    return integer_at(literal.type, literal.value);
}

std::expected<Polynomial, CoreError> polynomial(const Term& normal, IntType type, const CoreLimits& limits) {
    if (!is_supported(type)) {
        return fail(CoreErrorKind::MalformedType, "polynomial over an unsupported integer type");
    }
    std::uint64_t steps = 0;
    Reader reader(type, limits, steps);
    auto work = reader.read(normal, 0);
    if (!work) {
        return std::unexpected(work.error());
    }
    return finish(*work);
}

Term render_factors(const IntType& type, const std::vector<Term>& factors) {
    Term product = factors.front();
    for (std::size_t index = 1; index < factors.size(); ++index) {
        product = Term::primitive(PrimOp::MulWrap, type, operands_of(std::move(product), Term{factors[index]}));
    }
    return product;
}

Term render(const Polynomial& polynomial) {
    const IntType& type = polynomial.type;
    // At a machine type a residue above 2^(width-1) is a negative coefficient;
    // at `@Z` a coefficient is negative when it is below zero.
    const auto negative = [&type](Wide coefficient) {
        return is_unbounded(type) ? coefficient < 0 : residue(coefficient) > half(type);
    };
    const auto magnitude = [&type](Wide coefficient) {
        return ring_negate(type, coefficient);
    };
    const auto scaled = [&type](const std::vector<Term>& factors, Wide coefficient) {
        Term product = render_factors(type, factors);
        if (coefficient == 1) {
            return product;
        }
        return Term::primitive(PrimOp::MulWrap, type, operands_of(literal_of(type, coefficient), std::move(product)));
    };

    // Terms with a positive coefficient are added, in monomial order; then the
    // others are subtracted, in monomial order; the constant comes last. The
    // shape is a function of the polynomial alone.
    std::optional<Term> sum;
    for (const Monomial& monomial : polynomial.monomials) {
        if (negative(monomial.coefficient)) {
            continue;
        }
        Term term = scaled(monomial.factors, monomial.coefficient);
        sum = sum ? Term::primitive(PrimOp::AddWrap, type, operands_of(std::move(*sum), std::move(term)))
                  : std::move(term);
    }
    for (const Monomial& monomial : polynomial.monomials) {
        if (!negative(monomial.coefficient)) {
            continue;
        }
        Term term = scaled(monomial.factors, magnitude(monomial.coefficient));
        Term minuend = sum ? std::move(*sum) : literal_of(type, 0);
        sum = Term::primitive(PrimOp::SubWrap, type, operands_of(std::move(minuend), std::move(term)));
    }
    if (polynomial.constant != 0) {
        if (!sum) {
            return literal_of(type, polynomial.constant);
        }
        if (negative(polynomial.constant)) {
            Term constant = literal_of(type, magnitude(polynomial.constant));
            return Term::primitive(PrimOp::SubWrap, type, operands_of(std::move(*sum), std::move(constant)));
        }
        Term constant = literal_of(type, polynomial.constant);
        return Term::primitive(PrimOp::AddWrap, type, operands_of(std::move(*sum), std::move(constant)));
    }
    return sum ? std::move(*sum) : literal_of(type, 0);
}

std::expected<Term, CoreError> normalize_primitive(PrimOp op, IntType type, std::vector<Term> operands,
                                                   const CoreLimits& limits, std::uint64_t& steps) {
    if (operands.size() != arity(op) || !is_supported(type)) {
        // Only well-typed terms reach normalization through the checker; a
        // malformed one is left as it stands, which folds nothing.
        return Term::primitive(op, type, std::move(operands));
    }

    if (is_arithmetic(op)) {
        Reader reader(type, limits, steps);
        auto work = reader.read(Term::primitive(op, type, std::move(operands)), 0);
        if (!work) {
            return std::unexpected(work.error());
        }
        return render(finish(*work));
    }

    switch (op) {
        case PrimOp::Not:
            return negate(std::move(operands[0]));

        case PrimOp::Select: {
            if (const auto* condition = std::get_if<Literal>(&operands[0].node);
                condition != nullptr && condition->type == kBoolean &&
                (condition->value == 0 || condition->value == 1)) {
                return std::move(operands[condition->value == 1 ? 1 : 2]);
            }
            if (operands[1] == operands[2]) {
                return std::move(operands[1]);
            }
            if (const auto* inverted = std::get_if<Prim>(&operands[0].node);
                inverted != nullptr && inverted->op == PrimOp::Not && inverted->arguments.size() == 1) {
                return Term::primitive(PrimOp::Select, type,
                                       {inverted->arguments[0], std::move(operands[2]), std::move(operands[1])});
            }
            return Term::primitive(PrimOp::Select, type, std::move(operands));
        }

        case PrimOp::Equal:
        case PrimOp::NotEqual: {
            // a == b exactly when a - b is zero in the ring, so the comparison
            // is stated of the difference. Of the difference and its negation,
            // which state the same comparison, the lesser in term order is kept.
            Reader reader(type, limits, steps);
            auto lhs = reader.read(operands[0], 0);
            if (!lhs) {
                return std::unexpected(lhs.error());
            }
            auto rhs = reader.read(operands[1], 0);
            if (!rhs) {
                return std::unexpected(rhs.error());
            }
            // Named before the call, as in `Reader::read`.
            Work& into = *lhs;
            const Work& added = *rhs;
            auto difference = reader.sum(std::move(into), added, minus_one(type));
            if (!difference) {
                return std::unexpected(difference.error());
            }
            const Polynomial polynomial = finish(*difference);
            Term equal = Term::literal(kBoolean, polynomial.constant == 0 ? 1 : 0);
            if (!polynomial.monomials.empty()) {
                Term positive = render(polynomial);
                Term opposite = render(negated(polynomial));
                equal = Term::primitive(
                    PrimOp::Equal, type,
                    {std::is_lteq(compare(positive, opposite)) ? std::move(positive) : std::move(opposite),
                     literal_of(type, 0)});
            }
            return op == PrimOp::Equal ? equal : negate(std::move(equal));
        }

        // The first operand moved is named before the call, as in `Reader::read`.
        case PrimOp::Less: {
            Term& lhs = operands[0];
            return less(type, std::move(lhs), std::move(operands[1]));
        }
        case PrimOp::Greater: {
            Term& lhs = operands[1];
            return less(type, std::move(lhs), std::move(operands[0]));
        }
        case PrimOp::LessEqual: {
            Term& lhs = operands[1];
            return negate(less(type, std::move(lhs), std::move(operands[0])));
        }
        case PrimOp::GreaterEqual: {
            Term& lhs = operands[0];
            return negate(less(type, std::move(lhs), std::move(operands[1])));
        }

        case PrimOp::AddFits:
        case PrimOp::SubFits:
        case PrimOp::MulFits:
            return representability(op, type, std::move(operands));

        case PrimOp::Quotient:
        case PrimOp::Remainder: {
            // Folded only where the total definition decides the value: a
            // literal divisor of 0, 1 or -1, a literal dividend of 0, or two
            // literals. Anything else stays one opaque term (RFC 0019).
            const bool quotient = op == PrimOp::Quotient;
            const auto dividend = literal_value(operands[0], type);
            const auto divisor = literal_value(operands[1], type);
            if (divisor && *divisor == 0) {
                return quotient ? Term::literal(type, 0) : std::move(operands[0]);
            }
            if (dividend && divisor) {
                // At `@Z` neither result can exceed the dividend's magnitude,
                // so a well-typed literal folds to a well-typed literal. The
                // quotient of -2^127, which is no value of `@Z`, may have none.
                if (!is_representable(type, *dividend)) {
                    return overflow();
                }
                return Term::literal(type, quotient ? wrap_into(type, divide(*dividend, *divisor))
                                                    : remainder(*dividend, *divisor));
            }
            if (dividend && *dividend == 0) {
                return Term::literal(type, 0);
            }
            if (divisor && *divisor == 1) {
                return quotient ? std::move(operands[0]) : Term::literal(type, 0);
            }
            if (divisor && *divisor == -1) {
                // x / -1 is 0 - x, which wraps the least value to itself.
                if (!quotient) {
                    return Term::literal(type, 0);
                }
                return normalize_primitive(PrimOp::SubWrap, type, {Term::literal(type, 0), std::move(operands[0])},
                                           limits, steps);
            }
            return Term::primitive(op, type, std::move(operands));
        }

        case PrimOp::Convert:
            return conversion(type, std::move(operands[0]));

        case PrimOp::AddWrap:
        case PrimOp::SubWrap:
        case PrimOp::MulWrap:
            break;
    }
    return Term::primitive(op, type, std::move(operands));
}

} // namespace cppl::kernel
