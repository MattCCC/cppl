#include "nonlinear.hpp"

#include "bit_bounds.hpp"
#include "cppl/kernel/arithmetic.hpp"
#include "cppl/kernel/context.hpp"
#include "cppl/kernel/integer_facts.hpp"
#include "cppl/kernel/linear.hpp"
#include "cppl/kernel/proof.hpp"
#include "cppl/kernel/proposition.hpp"
#include "cppl/kernel/substitution.hpp"
#include "cppl/kernel/term.hpp"
#include "cppl/kernel/types.hpp"
#include "evidence_size.hpp"
#include "nonlinear_detail.hpp"
#include "refuter.hpp"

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
        if (k::is_arithmetic(primitive->op)) {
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
                if (variable >= bounds.size() || coefficient == 0) {
                    continue;
                }
                // coefficient * variable <= -c0 - (the least the others contribute).
                // A failed 128-bit intermediate gives no hint, never a wrapped
                // guess that could influence subsequent proof-search choices.
                std::optional<Wide> rest = detail::negated_bound(constraint.constant);
                for (const auto& [other, factor] : constraint.terms) {
                    if (other == variable || !rest) {
                        continue;
                    }
                    if (other >= bounds.size()) {
                        rest.reset();
                        break;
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
                const auto limit = detail::constraint_bound(*rest, coefficient);
                if (!limit) {
                    continue;
                }
                Bound& bound = bounds[variable];
                if (coefficient > 0) {
                    if (!bound.high || *limit < *bound.high) {
                        bound.high = limit;
                        tightened = true;
                    }
                } else {
                    if (!bound.low || *limit > *bound.low) {
                        bound.low = limit;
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
    Leaf(Refuter& refuter, std::span<const k::Type> binders, std::span<const k::ArithmeticFact> facts)
        : refuter_(refuter),
          binders_(binders),
          lemmas_(refuter) {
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
        if (k::is_unbounded(type)) {
            relate_exact(u, v);
            return;
        }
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

    // Order products sharing a factor whose sign is established.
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
        if (auto rectangular = rectangular_defined(goal, fits)) {
            return rectangular;
        }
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
                detail::linear(refuter_, binders_, facts_, k::Proposition::equality(k::Type{type}, operand, narrowed));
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
        auto decided = detail::linear(refuter_, binders_, {}, stated(rewritten[0], rewritten[1]));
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
            auto refuted = detail::linear(refuter_, binders_, facts_, k::Proposition::falsity());
            if (!refuted) {
                return std::nullopt;
            }
            return k::ProofTerm::falsity_elimination(std::move(*refuted));
        }
        return detail::linear(refuter_, binders_, facts_, goal);
    }

    // SPEC: ARITH-006, INDUCT-001. Compare two products without a common
    // factor using ab - cd = a(b - d) + d(a - c). The intermediate ad
    // cancels in the linear certificate. Both orientations and the two
    // pairings matter for signed factors. Only try this after ordinary
    // linear closure failed, and only for this small exact fragment.
    std::optional<k::ProofTerm> bridge(const k::Proposition& goal, std::span<const Product> products,
                                       std::optional<k::Term>* order_hint) {
        if (products.empty() || products.size() > 3 || !std::ranges::all_of(products, [](const Product& product) {
                return product.type == k::kMathInteger && product.factors.size() == 2;
            })) {
            return std::nullopt;
        }
        constexpr auto z = k::kMathInteger;
        const auto zero = detail::literal(z, 0);
        // A comparison of the factors can follow from the product
        // comparison. Ask for the two arms of the original Boolean test.
        // Each arm will have its own arithmetic facts and evidence.
        if (order_hint) {
            const auto* eq = std::get_if<k::Eq>(&goal.node);
            const auto* test = eq ? std::get_if<k::Prim>(&eq->lhs.node) : nullptr;
            if (test && test->type == z && (test->op == k::PrimOp::Less || test->op == k::PrimOp::LessEqual)) {
                *order_hint = eq->lhs;
            }
        }
        if (products.size() == 3) {
            // x^2, xy, y^2. The square of the ordered gap supplies a
            // linear inequality on the three monomials, for either sign.
            const auto cross =
                std::ranges::find_if(products, [](const Product& p) { return p.factors.front() != p.factors.back(); });
            if (cross == products.end()) {
                return std::nullopt;
            }
            const auto& x = cross->factors.front();
            const auto& y = cross->factors.back();
            const auto present = [&](const k::Term& t) {
                return std::ranges::any_of(
                    products, [&](const Product& p) { return p.factors.front() == t && p.factors.back() == t; });
            };
            if (present(x) && present(y)) {
                if (const auto gap = distance(x, y)) {
                    multiply_distances(*gap, *gap);
                    return close(goal);
                }
                if (order_hint) {
                    *order_hint = k::Term::primitive(k::PrimOp::LessEqual, z, {x, y});
                }
            }
            return std::nullopt;
        }
        if (products.size() == 1) {
            const auto& factors = products.front().factors;
            const auto x = distance(factors.front(), zero);
            const auto y = distance(factors.back(), zero);
            if (x && y) {
                // In particular xy >= x+y-1 for x,y >= 1 and
                // xy >= x+y for x,y >= 2. Use the strongest common
                // endpoint, with both bounds discharged by the lemma.
                for (const int low : {2, 1}) {
                    const auto end = detail::literal(z, low);
                    if (detail::follows(refuter_, binders_, facts_, detail::at_most(z, end, *x)) &&
                        detail::follows(refuter_, binders_, facts_, detail::at_most(z, end, *y))) {
                        multiply_distances(detail::minus(z, *x, end), detail::minus(z, *y, end));
                        return close(goal);
                    }
                }
            }
            // Also handle a multiplier bounded from above by one.
            for (std::size_t i = 0; i < 2; ++i) {
                const auto& scale = i == 0 ? x : y;
                const auto one = detail::literal(z, 1);
                if (scale && detail::follows(refuter_, binders_, facts_, detail::at_most(z, factors[1 - i], one))) {
                    scaled_gap(*scale, detail::minus(z, one, factors[1 - i]));
                    if (auto proof = close(goal)) {
                        return proof;
                    }
                }
            }
            return std::nullopt;
        }
        const auto& left = products.front().factors;
        const auto& right = products.back().factors;
        if (std::ranges::contains(right, left.front()) || std::ranges::contains(right, left.back())) {
            return std::nullopt;
        }
        for (std::size_t pairing = 0; pairing < 2; ++pairing) {
            if (pairing != 0 && (left.front() == left.back() || right.front() == right.back())) {
                break;
            }
            const auto first = distance(left.front(), right[pairing]);
            const auto second = distance(left.back(), right[1 - pairing]);
            if (!first || !second) {
                continue;
            }
            for (std::size_t side = 0; side < 2; ++side) {
                const auto a = distance(left[side], zero);
                const auto d = distance(right[(1 - side) ^ pairing], zero);
                if (a && d) {
                    scaled_gap(*a, side == 0 ? *second : *first);
                    scaled_gap(*d, side == 0 ? *first : *second);
                    if (auto proof = close(goal)) {
                        return proof;
                    }
                }
                if (left.front() == left.back() && right.front() == right.back()) {
                    break;
                }
            }
        }
        return std::nullopt;
    }

  private:
    void scaled_gap(const k::Term& magnitude, const k::Term& gap) {
        constexpr auto z = k::kMathInteger;
        const auto one = detail::literal(z, 1);
        // When the multiplier is positive, prove product >= gap.
        // Otherwise only product >= 0 follows. The lemma application
        // independently discharges the nonnegativity of both arguments.
        if (detail::follows(refuter_, binders_, facts_, detail::at_most(z, one, magnitude))) {
            multiply_distances(detail::minus(z, magnitude, one), gap);
        } else {
            multiply_distances(magnitude, gap);
        }
    }
    // Use the two existing checked integer rows (IntFacts.v 2 and 3) to
    // shrink the factors of a fitting corner product toward zero, one at a
    // time. This can prove asymmetric intervals which cannot fit into a pair
    // of narrower binary integer types. It introduces no kernel rule.
    std::optional<k::ProofTerm> rectangular_defined(const k::Proposition& goal, const k::Prim& fits) {
        if (!k::is_machine(fits.type) || fits.type.signedness != k::Signedness::Signed || fits.arguments.size() != 2) {
            return std::nullopt;
        }
        const auto& type = fits.type;
        const auto first = range(fits.arguments[0], type);
        const auto second = range(fits.arguments[1], type);
        if (!first || !second) {
            return std::nullopt;
        }
        const auto fit = [&](const k::Term& a, const k::Term& b) {
            return k::predicate(k::Term::primitive(k::PrimOp::MulFits, type, {a, b}), true);
        };
        const auto zero = detail::literal(type, 0);
        const auto endpoint = [&](const k::Term& value, const Range& bounds, bool positive) -> std::optional<k::Term> {
            const auto sign = positive ? detail::at_most(type, zero, value) : detail::at_most(type, value, zero);
            if (!detail::establish(refuter_, binders_, facts_, sign)) {
                return std::nullopt;
            }
            return detail::literal(type, positive ? bounds.high : bounds.low);
        };
        const auto shrink = [&](std::vector<Known>& known, bool positive, const k::Term& value, const k::Term& bound,
                                const k::Term& factor) {
            const std::uint32_t row = positive ? 2 : 3;
            std::vector<k::Type> types{k::Type{type}};
            const auto statement = k::int_row(row, types);
            if (!statement) {
                return false;
            }
            const k::Term arguments[] = {value, bound, factor};
            auto instance = detail::apply(refuter_, binders_, known, *statement,
                                          k::ProofTerm::int_fact(row, std::move(types)), arguments);
            if (!instance) {
                return false;
            }
            known.push_back(std::move(*instance));
            return true;
        };
        for (const bool a_positive : {true, false}) {
            const auto a = endpoint(fits.arguments[0], *first, a_positive);
            if (!a) {
                continue;
            }
            for (const bool b_positive : {true, false}) {
                const auto b = endpoint(fits.arguments[1], *second, b_positive);
                if (!b) {
                    continue;
                }
                const auto corner =
                    detail::product(a_positive ? first->high : first->low, b_positive ? second->high : second->low);
                if (!corner || !k::is_representable(type, *corner)) {
                    continue;
                }
                std::vector<Known> known = facts_;
                const auto corner_goal = fit(*b, *a);
                auto established = detail::establish(refuter_, binders_, known, corner_goal);
                if (!established) {
                    continue;
                }
                known.push_back(Known{corner_goal, std::move(*established)});
                if (!shrink(known, b_positive, fits.arguments[1], *b, *a)) {
                    continue;
                }
                // The next instance takes the other factor as its first
                // argument. Obtain the commuted fit from arithmetic, rather
                // than treating product representability as syntactically
                // interchangeable in the proof context.
                const auto commuted = fit(*a, fits.arguments[1]);
                auto symmetric = detail::establish(refuter_, binders_, known, commuted);
                if (!symmetric) {
                    continue;
                }
                known.push_back(Known{commuted, std::move(*symmetric)});
                if (!shrink(known, a_positive, fits.arguments[0], *a, fits.arguments[1])) {
                    continue;
                }
                if (auto proof = detail::establish(refuter_, binders_, known, goal)) {
                    return proof;
                }
            }
        }
        return std::nullopt;
    }

    void suppose(const k::Proposition& statement, const k::ProofTerm& proof, std::span<const k::Term> arguments) {
        auto used = detail::apply(refuter_, binders_, facts_, statement, proof, arguments);
        if (!used) {
            return;
        }
        if (!kept_.take(used->evidence.size())) {
            return;
        }
        std::vector<Known> parts;
        detail::split(used->proposition, used->evidence, parts);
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

    // A nonnegative distance from a known endpoint. Each endpoint is only
    // a candidate. The lemma application will prove the sign again.
    std::optional<k::Term> distance(const k::Term& a, const k::Term& b) {
        constexpr auto z = k::kMathInteger;
        for (const bool reverse : {false, true}) {
            const auto& low = reverse ? b : a;
            const auto& high = reverse ? a : b;
            if (detail::follows(refuter_, binders_, facts_, detail::at_most(z, low, high))) {
                return detail::minus(z, high, low);
            }
        }
        return std::nullopt;
    }

    void multiply_distances(const k::Term& first, const k::Term& second) {
        if (const auto* lemma = lemmas_.natural_product()) {
            const k::Term arguments[] = {first, second};
            suppose(lemma->statement, lemma->proof, arguments);
        }
    }

    // The signs of u and v give the product's sign. A strictly positive
    // factor gives another bound by taking its distance from 1, likewise
    // -1 for a negative factor. The resulting inequalities are linear in
    // u, v and the monomial uv, even for an unbounded interval.
    void relate_exact(const k::Term& u, const k::Term& v) {
        constexpr auto z = k::kMathInteger;
        const auto zero = detail::literal(z, 0);
        const auto a = distance(u, zero);
        const auto b = distance(v, zero);
        if (!a || !b) {
            return;
        }
        multiply_distances(*a, *b);
        const auto one = detail::literal(z, 1);
        if (detail::follows(refuter_, binders_, facts_, detail::at_most(z, one, *a))) {
            multiply_distances(detail::minus(z, *a, one), *b);
        }
        if (u != v && detail::follows(refuter_, binders_, facts_, detail::at_most(z, one, *b))) {
            multiply_distances(*a, detail::minus(z, *b, one));
        }
    }

    void compare(const k::IntType& type, const k::Term& common, const k::Term& lhs, const k::Term& rhs) {
        if (k::is_unbounded(type)) {
            const auto factor = distance(common, detail::literal(type, 0));
            const auto difference = distance(lhs, rhs);
            if (factor && difference) {
                multiply_distances(*factor, *difference);
                const auto one = detail::literal(type, 1);
                if (detail::follows(refuter_, binders_, facts_, detail::at_most(type, one, *factor))) {
                    multiply_distances(detail::minus(type, *factor, one), *difference);
                }
            }
            return;
        }
        const auto factor = range(common, type);
        if (!factor || (factor->low < 0 && factor->high > 0)) {
            return;
        }
        for (const bool reversed : {false, true}) {
            const k::Term& lower = reversed ? rhs : lhs;
            const k::Term& upper = reversed ? lhs : rhs;
            if (!detail::linear(refuter_, binders_, facts_, detail::at_most(type, lower, upper))) {
                continue;
            }
            const auto below = range(lower, type);
            const auto above = range(upper, type);
            if (!below || !above) {
                return;
            }
            // SPEC: ARITH-006. For f <= 0, order (-f)*(-upper) and
            // (-f)*(-lower). Both products normalize to the originals.
            // Each negated argument must lie in the lemma's machine range.
            if (factor->low < 0) {
                if (factor->low == k::minimum_value(type) || below->low == k::minimum_value(type)) {
                    return;
                }
                const auto* reversed_order =
                    lemmas_.ordered(detail::Monotone{type, -above->high, -below->low, -factor->low});
                if (reversed_order) {
                    const auto zero = detail::literal(type, 0);
                    const k::Term arguments[] = {detail::minus(type, zero, common), detail::minus(type, zero, upper),
                                                 detail::minus(type, zero, lower)};
                    suppose(reversed_order->statement, reversed_order->proof, arguments);
                }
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
                if (detail::arithmetic_reads(fact.proposition)) {
                    propositions.push_back(fact.proposition);
                }
            }
            auto built = k::arithmetic_system(refuter_.context(), propositions, k::Proposition::falsity(),
                                              k::CoreLimits{}, binders_);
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

    // The range of the value a conversion to `type` reads, where `type` holds
    // all of it and the conversion so changes nothing.
    std::optional<Range> kept_by_conversion(const k::IntType& type, const k::Term& term) {
        const auto* conversion = std::get_if<k::Prim>(&term.node);
        if (conversion == nullptr || conversion->op != k::PrimOp::Convert || conversion->arguments.size() != 1) {
            return std::nullopt;
        }
        const auto source = k::type_of(refuter_.context(), binders_, conversion->arguments[0]);
        if (!source || !source->is_integer()) {
            return std::nullopt;
        }
        const auto before = range(conversion->arguments[0], source->integer_type());
        if (!before || !k::is_representable(type, before->low) || !k::is_representable(type, before->high)) {
            return std::nullopt;
        }
        return before;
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
        if (factors.size() == 1) {
            if (const auto before = kept_by_conversion(type, factors.front())) {
                result = {std::max(result.first, before->low), std::min(result.second, before->high)};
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
        const auto normal = k::normalize(refuter_.context(), term, k::CoreLimits{});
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
                    detail::linear(refuter_, binders_, facts_,
                                   detail::at_most(type, detail::literal(type, low), term))) {
                    result.low = low;
                    low_found = true;
                }
                if (!high_found && high < result.high &&
                    detail::linear(refuter_, binders_, facts_,
                                   detail::at_most(type, term, detail::literal(type, high)))) {
                    result.high = high;
                    high_found = true;
                }
            }
        }
        ranges_.emplace_back(key, result);
        return result;
    }

    Refuter& refuter_;
    std::span<const k::Type> binders_;
    std::vector<Known> facts_;
    detail::Lemmas lemmas_;
    // The system the equalities among the facts state, and the bounds guessed
    // from it, each built when first asked for after a fact is added.
    struct Guess {
        bool built = false;
        std::vector<Bound> bounds;
    };
    EvidenceBudget kept_{kMaxKeptEvidence};
    k::ArithmeticSystem system_;
    bool system_built_ = false;
    Guess unwrapped_;
    Guess wrapped_;
    std::vector<std::pair<std::pair<k::IntType, k::Term>, Range>> ranges_;
};

} // namespace

std::vector<OperandRange> operand_ranges(Refuter& refuter, std::span<const kernel::Type> binders,
                                         std::span<const kernel::ArithmeticFact> facts,
                                         std::span<const kernel::Term> operands) {
    std::vector<kernel::Proposition> premises;
    for (const auto& fact : facts) {
        if (detail::arithmetic_reads(fact.proposition)) {
            premises.push_back(fact.proposition);
        }
    }
    const auto system = kernel::arithmetic_system(refuter.context(), premises, kernel::Proposition::falsity(),
                                                  kernel::CoreLimits{}, binders);
    if (!system) {
        return {};
    }
    const auto bounds = propagate(*system, false);
    std::vector<OperandRange> result;
    for (const auto& operand : operands) {
        const auto type = kernel::type_of(refuter.context(), binders, operand);
        if (!type || !type->is_integer()) {
            continue;
        }
        const auto integer = type->integer_type();
        Bound range;
        if (kernel::is_machine(integer)) {
            range = {kernel::minimum_value(integer), kernel::maximum_value(integer)};
        }
        for (std::size_t i = 0; i < bounds.size(); ++i) {
            const auto& variable = system->variables[i];
            if (variable.role == kernel::VariableRole::Value && variable.type == integer && variable.term == operand) {
                range = bounds[i];
                break;
            }
        }
        if (range.low && range.high && *range.low <= *range.high && kernel::is_representable(integer, *range.low) &&
            kernel::is_representable(integer, *range.high)) {
            result.push_back({operand, integer, *range.low, *range.high});
        }
    }
    return result;
}

std::optional<kernel::ProofTerm> nonlinear_evidence(Refuter& refuter, std::span<const kernel::Type> binders,
                                                    std::span<const kernel::ArithmeticFact> facts,
                                                    const kernel::Proposition& goal,
                                                    std::optional<kernel::Term>* order_hint) {
    const auto* equality = std::get_if<k::Eq>(&goal.node);
    if (equality == nullptr && !std::holds_alternative<k::Falsity>(goal.node)) {
        return std::nullopt;
    }
    // Products of two operands' bits, related to the operands (bit_bounds.hpp).
    if (auto bits = bitwise_evidence(refuter, binders, facts, goal)) {
        return bits;
    }
    std::vector<Product> products;
    collect(refuter.context(), goal, products);
    for (const auto& fact : facts) {
        collect(refuter.context(), fact.proposition, products);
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
    Leaf leaf(refuter, binders, facts);
    for (const Product& product : products) {
        leaf.relate(product);
    }
    leaf.order(products);
    if (fits != nullptr) {
        return leaf.defined(goal);
    }
    if (auto proof = leaf.close(goal)) {
        return proof;
    }
    return leaf.bridge(goal, products, order_hint);
}

} // namespace cppl::automation
