#include "nonlinear.hpp"

#include "bit_bounds.hpp"
#include "cppl/kernel/arithmetic.hpp"
#include "cppl/kernel/context.hpp"
#include "cppl/kernel/linear.hpp"
#include "cppl/kernel/proof.hpp"
#include "cppl/kernel/proposition.hpp"
#include "cppl/kernel/substitution.hpp"
#include "cppl/kernel/term.hpp"
#include "cppl/kernel/types.hpp"
#include "nonlinear_detail.hpp"

#include <algorithm>
#include <cstddef>
#include <cstdint>
#include <optional>
#include <span>
#include <utility>
#include <variant>
#include <vector>

namespace cppl::automation {

namespace {

namespace k = kernel;
using Wide = k::Wide;
using detail::Known;

// Products one goal relates to their factors, and pairs of them compared by a
// common factor. Each costs lemmas and arithmetic steps, so the bounds keep a
// goal with many products from growing the search without end.
constexpr std::size_t kMaxProducts = 6;
constexpr std::size_t kMaxOrderings = 4;
// The most factors a product related here has.
constexpr std::size_t kMaxDegree = 4;

// A product of opaque factors at an integer type: a monomial of degree two or
// more (KERNEL.md 9), with its factors in the kernel's order.
struct Product {
    k::IntType type;
    std::vector<k::Term> factors;

    friend bool operator==(const Product&, const Product&) = default;
};

struct Range {
    Wide low = 0;
    Wide high = 0;
};

void add_product(Product product, std::vector<Product>& found) {
    if (product.factors.size() > kMaxDegree) {
        return;
    }
    // A product is related through the product of all its factors but the
    // last, so that one is related first.
    if (product.factors.size() > 2) {
        add_product(Product{product.type, {product.factors.begin(), product.factors.end() - 1}}, found);
    }
    if (!std::ranges::contains(found, product)) {
        found.push_back(std::move(product));
    }
}

// The products of unknowns a normal term mentions, wherever it mentions them.
void collect(const k::Term& term, std::vector<Product>& found) {
    if (const auto* primitive = std::get_if<k::Prim>(&term.node)) {
        // Only a machine type's products are related here: the lemmas count in
        // a machine type, and `@Z` has no range to bound a factor by.
        if (k::is_arithmetic(primitive->op) && k::is_machine(primitive->type)) {
            const auto read = k::polynomial(term, primitive->type, k::CoreLimits{});
            if (!read) {
                return;
            }
            for (const k::Monomial& monomial : read->monomials) {
                if (monomial.factors.size() >= 2) {
                    add_product(Product{primitive->type, monomial.factors}, found);
                }
                for (const k::Term& factor : monomial.factors) {
                    collect(factor, found);
                }
            }
            return;
        }
        for (const k::Term& argument : primitive->arguments) {
            collect(argument, found);
        }
    } else if (const auto* call = std::get_if<k::Call>(&term.node)) {
        for (const k::Term& argument : call->arguments) {
            collect(argument, found);
        }
    } else if (const auto* projection = std::get_if<k::Projection>(&term.node)) {
        for (const k::Term& argument : projection->arguments) {
            collect(argument, found);
        }
    } else if (const auto* element = std::get_if<k::Element>(&term.node)) {
        for (const k::Term& argument : element->arguments) {
            collect(argument, found);
        }
    }
}

void collect(const k::Context& context, const k::Proposition& proposition, std::vector<Product>& found) {
    const auto* equality = std::get_if<k::Eq>(&proposition.node);
    if (equality == nullptr || !equality->type.is_integer()) {
        return;
    }
    for (const k::Term* side : {&equality->lhs, &equality->rhs}) {
        if (const auto normal = k::normalize(context, *side, k::CoreLimits{})) {
            collect(*normal, found);
        }
    }
}

// The narrowest integer type holding every value of `range` whose values are
// all values of `within`: unsigned for a range that is not negative.
std::optional<k::IntType> narrowest(const Range& range, const k::IntType& within) {
    for (std::uint16_t width = 1; width < within.width; ++width) {
        const k::IntType candidate{width, range.low >= 0 ? k::Signedness::Unsigned : k::Signedness::Signed};
        if (range.low >= k::minimum_value(candidate) && range.high <= k::maximum_value(candidate) &&
            k::minimum_value(candidate) >= k::minimum_value(within) &&
            k::maximum_value(candidate) <= k::maximum_value(within)) {
            return candidate;
        }
    }
    return std::nullopt;
}

// A guess at where one variable of an arithmetic system lies.
struct Bound {
    std::optional<Wide> low;
    std::optional<Wide> high;
};

Wide floor_divide(Wide numerator, Wide denominator) {
    Wide quotient = k::divide(numerator, denominator);
    if (k::remainder(numerator, denominator) != 0 && ((numerator < 0) != (denominator < 0))) {
        --quotient;
    }
    return quotient;
}

// Each constraint `sum(c * v) + c0 <= 0` bounds each of its variables by the
// least the others can contribute, repeated until nothing tightens or a fixed
// number of rounds has passed. Disjunctions are not consulted. Empty where the
// bounds cross, which means the guess that every multiple is zero was wrong.
std::vector<Bound> propagate(const k::ArithmeticSystem& system, bool unwrapped) {
    constexpr std::size_t kRounds = 16;
    std::vector<Bound> bounds(system.variables.size());
    for (std::size_t index = 0; index < system.variables.size(); ++index) {
        const k::ArithmeticVariable& known = system.variables[index];
        if (known.role == k::VariableRole::Value) {
            if (k::is_machine(known.type)) {
                bounds[index] = Bound{k::minimum_value(known.type), k::maximum_value(known.type)};
            }
        } else if (unwrapped) {
            bounds[index] = Bound{Wide{0}, Wide{0}};
        } else if (known.lowest <= known.highest) {
            bounds[index] = Bound{known.lowest, known.highest};
        }
    }
    for (std::size_t round = 0; round < kRounds; ++round) {
        bool tightened = false;
        for (const k::LinearConstraint& constraint : system.constraints) {
            for (const auto& [variable, coefficient] : constraint.terms) {
                // coefficient * variable <= -c0 - (the least the others contribute)
                std::optional<Wide> rest = -constraint.constant;
                for (const auto& [other, factor] : constraint.terms) {
                    if (other == variable || !rest) {
                        continue;
                    }
                    const auto& end = factor > 0 ? bounds[other].low : bounds[other].high;
                    const auto least = end ? detail::product(factor, *end) : std::nullopt;
                    if (!least || __builtin_sub_overflow(*rest, *least, &*rest)) {
                        rest.reset();
                    }
                }
                if (!rest) {
                    continue;
                }
                Bound& bound = bounds[variable];
                if (coefficient > 0) {
                    const Wide high = floor_divide(*rest, coefficient);
                    if (!bound.high || high < *bound.high) {
                        bound.high = high;
                        tightened = true;
                    }
                } else {
                    const Wide low = -floor_divide(*rest, -coefficient);
                    if (!bound.low || low > *bound.low) {
                        bound.low = low;
                        tightened = true;
                    }
                }
                if (bound.low && bound.high && *bound.low > *bound.high) {
                    return {};
                }
            }
        }
        if (!tightened) {
            break;
        }
    }
    return bounds;
}

// The representative of a residue closest to zero, as the kernel reads a
// coefficient (KERNEL.md 12).
Wide centered(const k::IntType& type, Wide residue) {
    const Wide modulus = Wide{1} << type.width;
    const Wide value = Wide{residue} & (modulus - 1);
    return value > modulus / 2 ? value - modulus : value;
}

class Leaf {
  public:
    Leaf(const k::Context& context, std::span<const k::Type> binders, std::span<const k::ArithmeticFact> facts)
        : context_(context),
          binders_(binders),
          lemmas_(context) {
        for (const auto& fact : facts) {
            facts_.push_back(Known{fact.proposition, *fact.evidence});
        }
    }

    // Supposes what a lemma about `product` gives: the McCormick inequalities
    // and the bounds of a product of two ranges, or the bounds of a square.
    void relate(const Product& product) {
        const k::IntType& type = product.type;
        const k::Term u = product.factors.size() == 2
                              ? product.factors.front()
                              : k::render_factors(type, {product.factors.begin(), product.factors.end() - 1});
        const k::Term& v = product.factors.back();
        const auto first = range(u, type);
        const auto second = range(v, type);
        if (!first || !second) {
            return;
        }
        const detail::Lemma* lemma = nullptr;
        std::vector<k::Term> arguments{u, v};
        if (u == v && first->low < 0 && first->high > 0) {
            lemma = lemmas_.square(type, first->low, first->high);
            arguments.pop_back();
        } else {
            lemma = lemmas_.rectangle(detail::Rectangle{type, first->low, first->high, second->low, second->high});
        }
        if (lemma != nullptr) {
            suppose(lemma->statement, lemma->proof, arguments);
        }
    }

    // Supposes `f*g <= f*h` for two products with a common factor `f` that is
    // not negative, where `g <= h` is shown.
    void order(const std::vector<Product>& products) {
        std::size_t attempts = 0;
        for (std::size_t first = 0; first < products.size(); ++first) {
            for (std::size_t second = first + 1; second < products.size(); ++second) {
                const Product& lhs = products[first];
                const Product& rhs = products[second];
                if (lhs.factors.size() != 2 || rhs.factors.size() != 2 || !(lhs.type == rhs.type)) {
                    continue;
                }
                for (std::size_t left = 0; left < 2; ++left) {
                    for (std::size_t right = 0; right < 2; ++right) {
                        if (lhs.factors[left] == rhs.factors[right] &&
                            lhs.factors[1 - left] != rhs.factors[1 - right]) {
                            if (++attempts > kMaxOrderings) {
                                return;
                            }
                            compare(lhs.type, lhs.factors[left], lhs.factors[1 - left], rhs.factors[1 - right]);
                        }
                    }
                }
            }
        }
    }

    // Evidence for `mul_fits(p, q) == 1`: each operand is rewritten as itself
    // converted through the narrowest type holding its proven range, after
    // which the kernel decides the product fits from those types alone
    // (KERNEL.md 12, representability). Each rewriting equality is a linear
    // step from the operand's range.
    std::optional<k::ProofTerm> defined(const k::Proposition& goal) {
        const auto& equality = std::get<k::Eq>(goal.node);
        const auto& fits = std::get<k::Prim>(equality.lhs.node);
        const k::IntType& type = fits.type;
        std::vector<k::Term> rewritten;
        std::vector<k::ProofTerm> equalities;
        for (const k::Term& operand : fits.arguments) {
            const auto bounds = range(operand, type);
            const auto through = bounds ? narrowest(*bounds, type) : std::nullopt;
            if (!through) {
                return std::nullopt;
            }
            k::Term narrowed = detail::converted(type, detail::converted(*through, operand));
            auto equal =
                detail::linear(context_, binders_, facts_, k::Proposition::equality(k::Type{type}, operand, narrowed));
            if (!equal) {
                return std::nullopt;
            }
            rewritten.push_back(std::move(narrowed));
            equalities.push_back(std::move(*equal));
        }
        const auto stated = [&](const k::Term& lhs, const k::Term& rhs) {
            return k::Proposition::equality(equality.type, k::Term::primitive(k::PrimOp::MulFits, type, {lhs, rhs}),
                                            equality.rhs);
        };
        auto decided = detail::linear(context_, binders_, {}, stated(rewritten[0], rewritten[1]));
        if (!decided) {
            return std::nullopt;
        }
        const k::Proposition first = stated(detail::variable(0), k::shift(fits.arguments[1], 1));
        const k::Proposition second = stated(k::shift(rewritten[0], 1), detail::variable(0));
        if (!(k::instantiate(first, fits.arguments[0]) == goal)) {
            return std::nullopt;
        }
        return k::ProofTerm::equality_elimination(
            k::Type{type}, fits.arguments[0], rewritten[0], first, std::move(equalities[0]),
            k::ProofTerm::equality_elimination(k::Type{type}, fits.arguments[1], rewritten[1], second,
                                               std::move(equalities[1]), std::move(*decided)));
    }

    // The goal by one linear step over the facts and everything supposed.
    [[nodiscard]] std::optional<k::ProofTerm> close(const k::Proposition& goal) const {
        const auto* equality = std::get_if<k::Eq>(&goal.node);
        if (equality != nullptr && !equality->type.is_integer()) {
            auto refuted = detail::linear(context_, binders_, facts_, k::Proposition::falsity());
            if (!refuted) {
                return std::nullopt;
            }
            return k::ProofTerm::falsity_elimination(std::move(*refuted));
        }
        return detail::linear(context_, binders_, facts_, goal);
    }

  private:
    void suppose(const k::Proposition& statement, const k::ProofTerm& proof, std::span<const k::Term> arguments) {
        auto used = detail::apply(context_, binders_, facts_, statement, proof, arguments);
        if (!used) {
            return;
        }
        std::vector<Known> parts;
        detail::split(used->proposition, std::move(used->evidence), parts);
        for (auto& part : parts) {
            if (std::holds_alternative<k::Eq>(part.proposition.node) &&
                std::ranges::none_of(facts_,
                                     [&](const Known& known) { return known.proposition == part.proposition; })) {
                facts_.push_back(std::move(part));
            }
        }
        // A range already established stays true as facts are added, so only
        // what was guessed from the facts is guessed again.
        system_built_ = false;
        unwrapped_.built = false;
        wrapped_.built = false;
    }

    void compare(const k::IntType& type, const k::Term& common, const k::Term& lhs, const k::Term& rhs) {
        const auto factor = range(common, type);
        if (!factor || factor->low < 0) {
            return;
        }
        for (const bool reversed : {false, true}) {
            const k::Term& lower = reversed ? rhs : lhs;
            const k::Term& upper = reversed ? lhs : rhs;
            if (!detail::linear(context_, binders_, facts_, detail::at_most(type, lower, upper))) {
                continue;
            }
            const auto below = range(lower, type);
            const auto above = range(upper, type);
            if (!below || !above) {
                return;
            }
            const detail::Lemma* lemma = lemmas_.ordered(detail::Monotone{type, below->low, above->high, factor->high});
            if (lemma != nullptr) {
                const k::Term arguments[] = {common, lower, upper};
                suppose(lemma->statement, lemma->proof, arguments);
            }
            return;
        }
    }

    // Bounds for each variable of the system the facts state, found by letting
    // every constraint bound each of its variables by the others' bounds until
    // nothing tightens. With `unwrapped`, every multiple of 2^width is taken to
    // be zero, which is exact where nothing wraps and only a guess otherwise.
    // Either way these are guesses: every bound used is then established by a
    // linear step the kernel checks.
    const std::vector<Bound>* bounds(bool unwrapped) {
        if (!system_built_) {
            std::vector<k::Proposition> propositions;
            for (const Known& fact : facts_) {
                if (std::holds_alternative<k::Eq>(fact.proposition.node)) {
                    propositions.push_back(fact.proposition);
                }
            }
            auto built =
                k::arithmetic_system(context_, propositions, k::Proposition::falsity(), k::CoreLimits{}, binders_);
            system_ = built ? std::move(*built) : k::ArithmeticSystem{};
            system_built_ = true;
        }
        Guess& cached = unwrapped ? unwrapped_ : wrapped_;
        if (!cached.built) {
            cached.bounds = propagate(system_, unwrapped);
            cached.built = true;
        }
        return cached.bounds.empty() && !system_.variables.empty() ? nullptr : &cached.bounds;
    }

    // Where the facts put a monomial's value, as `bounds` guesses it.
    std::pair<Wide, Wide> monomial_range(const k::IntType& type, const std::vector<k::Term>& factors, bool unwrapped) {
        std::pair<Wide, Wide> result{k::minimum_value(type), k::maximum_value(type)};
        const std::vector<Bound>* found = bounds(unwrapped);
        if (found == nullptr) {
            return result;
        }
        const k::Term key = k::render_factors(type, factors);
        for (std::size_t index = 0; index < system_.variables.size(); ++index) {
            const k::ArithmeticVariable& known = system_.variables[index];
            if (known.role == k::VariableRole::Value && known.type == type && known.term == key) {
                result = {(*found)[index].low.value_or(result.first), (*found)[index].high.value_or(result.second)};
                break;
            }
        }
        return result;
    }

    // A guess at the least and greatest value of a polynomial, from its
    // monomials' ranges, as if nothing wrapped.
    std::optional<std::pair<Wide, Wide>> guess(const k::Polynomial& read, const k::IntType& type, bool unwrapped) {
        Wide low = k::value_of(type, read.constant);
        Wide high = low;
        for (const k::Monomial& monomial : read.monomials) {
            const auto [least, greatest] = monomial_range(type, monomial.factors, unwrapped);
            const Wide coefficient = centered(type, monomial.coefficient);
            const auto first = detail::product(coefficient, least);
            const auto second = detail::product(coefficient, greatest);
            if (!first || !second || __builtin_add_overflow(low, std::min(*first, *second), &low) ||
                __builtin_add_overflow(high, std::max(*first, *second), &high)) {
                return std::nullopt;
            }
        }
        return std::pair{low, high};
    }

    // The range of `term`, each end established by a linear step: the tightest
    // guess that is, and otherwise the end of its type, which always holds.
    std::optional<Range> range(const k::Term& term, const k::IntType& type) {
        if (!k::is_machine(type)) {
            return std::nullopt;
        }
        const auto normal = k::normalize(context_, term, k::CoreLimits{});
        if (!normal) {
            return std::nullopt;
        }
        const auto key = std::pair{type, *normal};
        if (const auto found = std::ranges::find(ranges_, key, [](const auto& entry) { return entry.first; });
            found != ranges_.end()) {
            return found->second;
        }
        Range result{k::minimum_value(type), k::maximum_value(type)};
        if (const auto* literal = std::get_if<k::Literal>(&normal->node)) {
            result = Range{k::literal_integer(*literal), k::literal_integer(*literal)};
        } else if (const auto read = k::polynomial(*normal, type, k::CoreLimits{})) {
            bool low_found = false;
            bool high_found = false;
            for (const bool unwrapped : {true, false}) {
                const auto candidate = guess(*read, type, unwrapped);
                if (!candidate) {
                    continue;
                }
                const Wide low = std::max(candidate->first, k::minimum_value(type));
                const Wide high = std::min(candidate->second, k::maximum_value(type));
                if (!low_found && low > result.low &&
                    detail::linear(context_, binders_, facts_,
                                   detail::at_most(type, detail::literal(type, low), term))) {
                    result.low = low;
                    low_found = true;
                }
                if (!high_found && high < result.high &&
                    detail::linear(context_, binders_, facts_,
                                   detail::at_most(type, term, detail::literal(type, high)))) {
                    result.high = high;
                    high_found = true;
                }
            }
        }
        ranges_.emplace_back(key, result);
        return result;
    }

    const k::Context& context_;
    std::span<const k::Type> binders_;
    std::vector<Known> facts_;
    detail::Lemmas lemmas_;
    // The system the equalities among the facts state, and the bounds guessed
    // from it, each built when first asked for after a fact is added.
    struct Guess {
        bool built = false;
        std::vector<Bound> bounds;
    };
    k::ArithmeticSystem system_;
    bool system_built_ = false;
    Guess unwrapped_;
    Guess wrapped_;
    std::vector<std::pair<std::pair<k::IntType, k::Term>, Range>> ranges_;
};

} // namespace

std::optional<kernel::ProofTerm> nonlinear_evidence(const kernel::Context& context,
                                                    std::span<const kernel::Type> binders,
                                                    std::span<const kernel::ArithmeticFact> facts,
                                                    const kernel::Proposition& goal) {
    const auto* equality = std::get_if<k::Eq>(&goal.node);
    if (equality == nullptr && !std::holds_alternative<k::Falsity>(goal.node)) {
        return std::nullopt;
    }
    // Products of two operands' bits, related to the operands (bit_bounds.hpp).
    if (auto bits = bitwise_evidence(context, binders, facts, goal)) {
        return bits;
    }
    std::vector<Product> products;
    collect(context, goal, products);
    for (const auto& fact : facts) {
        collect(context, fact.proposition, products);
    }
    // A signed product's definedness, `mul_fits(p, q) == 1` with neither
    // operand a constant, which linear arithmetic already decides.
    const k::Prim* fits = nullptr;
    if (equality != nullptr && equality->type == k::Type{k::kBoolean}) {
        const auto* primitive = std::get_if<k::Prim>(&equality->lhs.node);
        const auto* one = std::get_if<k::Literal>(&equality->rhs.node);
        if (primitive != nullptr && primitive->op == k::PrimOp::MulFits && primitive->arguments.size() == 2 &&
            one != nullptr && one->value == 1 && std::ranges::none_of(primitive->arguments, [](const k::Term& operand) {
                return std::holds_alternative<k::Literal>(operand.node);
            })) {
            fits = primitive;
        }
    }
    if (products.empty() && fits == nullptr) {
        return std::nullopt;
    }
    std::ranges::stable_sort(products, {}, [](const Product& product) { return product.factors.size(); });
    if (products.size() > kMaxProducts) {
        products.resize(kMaxProducts);
    }
    Leaf leaf(context, binders, facts);
    for (const Product& product : products) {
        leaf.relate(product);
    }
    leaf.order(products);
    if (fits != nullptr) {
        return leaf.defined(goal);
    }
    return leaf.close(goal);
}

} // namespace cppl::automation
