#include "float_bounds.hpp"

#include "cppl/kernel/check.hpp"
#include "cppl/kernel/context.hpp"
#include "cppl/kernel/floating.hpp"
#include "cppl/kernel/proof.hpp"
#include "cppl/kernel/proposition.hpp"
#include "cppl/kernel/substitution.hpp"
#include "cppl/kernel/term.hpp"
#include "cppl/kernel/types.hpp"
#include "float_rows.hpp"

#include <algorithm>
#include <cstddef>
#include <cstdint>
#include <optional>
#include <utility>
#include <variant>
#include <vector>

namespace cppl::automation {

namespace {

namespace k = kernel;

// The rows of the kernel's float lemma table used here, by the number the
// table gives each (kernel/src/float_facts.cpp).
constexpr std::uint32_t kFaddLeft = 13;      // x <= y gives x + z <= y + z
constexpr std::uint32_t kFmulLeft = 14;      // 0 <= z gives x * z <= y * z
constexpr std::uint32_t kFromInteger = 15;  // x <= y gives round(x) <= round(y)
constexpr std::uint32_t kTotal = 19;         // x <= y or y <= x, neither a NaN
constexpr std::uint32_t kNotNan = 23;        // finite gives no NaN
constexpr std::uint32_t kNotInf = 24;        // finite gives no infinity
constexpr std::uint32_t kBetween = 26;       // between finite bounds is finite
constexpr std::uint32_t kFneg = 30;          // x <= y gives -y <= -x
constexpr std::uint32_t kLessDiffers = 31;   // x < y gives x != y
constexpr std::uint32_t kGreaterDiff = 32;   // x < y gives y != x
constexpr std::uint32_t kTransitive = 33;    // x <= y <= z
constexpr std::uint32_t kLeLt = 34;          // x <= y < z gives x < z
constexpr std::uint32_t kLtLe = 35;          // x < y <= z gives x < z
constexpr std::uint32_t kLtToLe = 36;        // x < y gives x <= y
constexpr std::uint32_t kFaddRight = 37;     // z + x <= z + y
constexpr std::uint32_t kFsubLeft = 38;      // x - z <= y - z
constexpr std::uint32_t kFsubRight = 39;     // z - y <= z - x
constexpr std::uint32_t kFmulRight = 40;     // 0 <= z gives z * x <= z * y
constexpr std::uint32_t kFmulLeftNeg = 41;   // z <= 0 gives y * z <= x * z
constexpr std::uint32_t kFmulRightNeg = 42;  // z <= 0 gives z * y <= z * x
constexpr std::uint32_t kFdivLeft = 43;      // 0 < z gives x / z <= y / z
constexpr std::uint32_t kFdivLeftNeg = 44;   // z < 0 gives y / z <= x / z
constexpr std::uint32_t kFdivPositive = 45;  // 0 <= z, 0 < x give z / y <= z / x
constexpr std::uint32_t kFdivPosNonpos = 46; // z <= 0, 0 < x give z / x <= z / y
constexpr std::uint32_t kFdivNegative = 47;  // 0 <= z, y < 0 give z / y <= z / x
constexpr std::uint32_t kFdivNegNonpos = 48; // z <= 0, y < 0 give z / x <= z / y

// The rows one decision instantiates, and the cases taken at once. A cost
// threshold of the search, not a statement about floating values.
constexpr std::size_t kMaxRowUses = 512;
constexpr std::size_t kMaxOpenCases = 2;

k::Term bit(std::int64_t value) {
    return k::Term::literal(k::kBoolean, value);
}

k::Proposition is1(k::Term term) {
    return k::Proposition::equality(k::Type{k::kBoolean}, std::move(term), bit(1));
}

k::Term f1(k::FloatOp op, const k::Type& type, k::Term operand) {
    return k::Term::float_primitive(op, type, {std::move(operand)});
}

k::Term f2(k::FloatOp op, const k::Type& type, k::Term lhs, k::Term rhs) {
    return k::Term::float_primitive(op, type, {std::move(lhs), std::move(rhs)});
}

k::Term zero(const k::Type& type) {
    return k::Term::float_literal(std::get<k::FloatType>(type.node).format, 0);
}

// Whether `term` is built of float literals alone, so the kernel's
// evaluation decides any comparison of it.
bool closed(const k::Term& term) {
    if (std::holds_alternative<k::FloatLiteral>(term.node)) {
        return true;
    }
    const auto* operation = std::get_if<k::FloatPrim>(&term.node);
    return operation != nullptr && operation->type.is_float() && std::ranges::all_of(operation->arguments, closed);
}

// `lower <= term <= upper` for literal bounds, with the evidence for each and
// for the term's finiteness. A strict premise is read as its `<=`: an order a
// strict premise gives is the generic row search's, which chains the premise
// with `fle_flt_trans` or `flt_fle_trans` and asks these bounds for the rest.
struct Range {
    k::Term lower;
    k::ProofTerm below;
    k::Term upper;
    k::ProofTerm above;
    k::ProofTerm finite;
};

// `low <= term <= high` where each bound is an operation at a literal
// operand, `low_at` and `high_at`.
struct Between {
    k::Term low;
    k::Term low_at;
    k::ProofTerm low_evidence;
    k::Term high;
    k::Term high_at;
    k::ProofTerm high_evidence;
};

// The sign of a term, by a literal bound of it: nonnegative or nonpositive.
struct Sign {
    bool nonnegative = false;
    k::ProofTerm evidence;
};

using Available = std::vector<std::pair<k::Proposition, k::ProofTerm>>;

void offer(const k::Proposition& proposition, k::ProofTerm evidence, Available& available) {
    if (const auto* conjunction = std::get_if<k::And>(&proposition.node)) {
        offer(*conjunction->left, k::ProofTerm::conjunction_elimination(proposition, evidence, false), available);
        offer(*conjunction->right, k::ProofTerm::conjunction_elimination(proposition, evidence, true), available);
    }
    available.emplace_back(proposition, std::move(evidence));
}

// The comparison `is1(op(lhs, rhs))` a premise states, if it states one.
const k::FloatPrim* comparison(const k::Proposition& proposition) {
    const auto* equality = std::get_if<k::Eq>(&proposition.node);
    if (equality == nullptr || equality->rhs != bit(1)) {
        return nullptr;
    }
    const auto* operation = std::get_if<k::FloatPrim>(&equality->lhs.node);
    if (operation == nullptr || (operation->op != k::FloatOp::FLt && operation->op != k::FloatOp::FLe) ||
        operation->arguments.size() != 2) {
        return nullptr;
    }
    return operation;
}

class Bounds {
  public:
    explicit Bounds(const FloatSearch& search) : search_(search) {
        const std::vector<k::Proposition> premises = search.premises();
        for (std::size_t index = 0; index < premises.size(); ++index) {
            offer(premises[index],
                  k::ProofTerm::hypothesis(k::HypothesisIndex{static_cast<std::uint32_t>(premises.size() - 1 - index)}),
                  available_);
        }
    }

    std::optional<FloatDecision> decide(const k::Term& atom) {
        const auto& operation = std::get<k::FloatPrim>(atom.node);
        const k::Type& type = operation.type;
        const std::vector<k::Term>& operands = operation.arguments;
        switch (operation.op) {
            case k::FloatOp::IsFinite:
            case k::FloatOp::IsInf:
            case k::FloatOp::IsNan: {
                const std::optional<Range> bounded = range(operands[0], type);
                if (!bounded.has_value()) {
                    return std::nullopt;
                }
                if (operation.op == k::FloatOp::IsFinite) {
                    return FloatDecision{atom, bit(1), bounded->finite};
                }
                std::optional<k::ProofTerm> excluded = apply(operation.op == k::FloatOp::IsInf ? kNotInf : kNotNan,
                                                             type, {operands[0]}, {bounded->finite});
                return decided(atom, 0, std::move(excluded));
            }
            case k::FloatOp::FLt:
                return decided(atom, 1, less(operands[0], operands[1], type));
            case k::FloatOp::FLe:
                return decided(atom, 1, at_most(operands[0], operands[1], type));
            case k::FloatOp::FEq:
                if (std::optional<k::ProofTerm> ordered = less(operands[0], operands[1], type)) {
                    return decided(atom, 0, apply(kLessDiffers, type, operands, {std::move(*ordered)}));
                }
                if (std::optional<k::ProofTerm> ordered = less(operands[1], operands[0], type)) {
                    return decided(atom, 0,
                                   apply(kGreaterDiff, type, {operands[1], operands[0]}, {std::move(*ordered)}));
                }
                return std::nullopt;
            default:
                return std::nullopt;
        }
    }

    std::optional<FloatCases> cases() const {
        return cases_;
    }

  private:
    static std::optional<FloatDecision> decided(const k::Term& atom, std::int64_t value,
                                                std::optional<k::ProofTerm> evidence) {
        if (!evidence.has_value()) {
            return std::nullopt;
        }
        return FloatDecision{atom, bit(value), std::move(*evidence)};
    }

    // Whether the kernel's evaluation decides `proposition`, a closed one,
    // to hold.
    bool holds(const k::Proposition& proposition) const {
        return k::check(*search_.context, proposition, k::ProofTerm::reflexivity(), k::CoreLimits{}).has_value();
    }

    bool holds_le(const k::Term& lhs, const k::Term& rhs, const k::Type& type) const {
        return holds(is1(f2(k::FloatOp::FLe, type, lhs, rhs)));
    }

    bool holds_lt(const k::Term& lhs, const k::Term& rhs, const k::Type& type) const {
        return holds(is1(f2(k::FloatOp::FLt, type, lhs, rhs)));
    }

    // Row `row` at `type`, instantiated at `arguments`, the outermost
    // quantifier's first, and applied to `premises` in order.
    std::optional<k::ProofTerm> apply(std::uint32_t row, const k::Type& type, const std::vector<k::Term>& arguments,
                                      std::vector<k::ProofTerm> premises,
                                      std::optional<k::IntType> source = std::nullopt) {
        if (++uses_ > kMaxRowUses) {
            return std::nullopt;
        }
        std::vector<k::Type> types{type};
        if (source) {
            types.emplace_back(*source);
        }
        std::optional<k::Proposition> current = k::float_row(row, types);
        if (!current.has_value()) {
            return std::nullopt;
        }
        k::ProofTerm proof = k::ProofTerm::float_fact(row, std::move(types));
        for (const k::Term& argument : arguments) {
            const auto* quantified = std::get_if<k::Forall>(&current->node);
            if (quantified == nullptr) {
                return std::nullopt;
            }
            k::Proposition body = k::instantiate(*quantified->body, argument);
            proof = k::ProofTerm::forall_elimination(*current, std::move(proof), argument);
            current = std::move(body);
        }
        for (k::ProofTerm& premise : premises) {
            const auto* implication = std::get_if<k::Implies>(&current->node);
            if (implication == nullptr) {
                return std::nullopt;
            }
            k::Proposition conclusion = *implication->conclusion;
            proof = k::ProofTerm::implication_elimination(*current, std::move(proof), std::move(premise));
            current = std::move(conclusion);
        }
        if (!std::holds_alternative<k::Eq>(current->node) && !std::holds_alternative<k::Or>(current->node)) {
            return std::nullopt;
        }
        return proof;
    }

    // `a <= c` from `a <= b` and `b <= c`.
    std::optional<k::ProofTerm> chain(const k::Type& type, const k::Term& a, const k::Term& b, const k::Term& c,
                                      std::optional<k::ProofTerm> ab, std::optional<k::ProofTerm> bc) {
        if (!ab.has_value() || !bc.has_value()) {
            return std::nullopt;
        }
        return apply(kTransitive, type, {a, b, c}, {std::move(*ab), std::move(*bc)});
    }

    std::optional<Range> range(const k::Term& term, const k::Type& type) {
        for (const auto& [known, bounded] : ranges_) {
            if (known == term) {
                return bounded;
            }
        }
        std::optional<Range> bounded = compute(term, type);
        ranges_.emplace_back(term, bounded);
        return bounded;
    }

    std::optional<Range> compute(const k::Term& term, const k::Type& type) {
        if (closed(term)) {
            if (!holds(is1(f1(k::FloatOp::IsFinite, type, term))) || !holds_le(term, term, type)) {
                return std::nullopt;
            }
            const k::ProofTerm same = k::ProofTerm::reflexivity();
            return Range{term, same, term, same, same};
        }
        return premised(term, type, through_operands(term, type));
    }

    // The range an operation's operands give it, where `term` is one.
    std::optional<Range> through_operands(const k::Term& term, const k::Type& type) {
        const auto* operation = std::get_if<k::FloatPrim>(&term.node);
        if (operation == nullptr || !(operation->type == type)) {
            return std::nullopt;
        }
        const std::vector<k::Term>& operands = operation->arguments;
        switch (operation->op) {
            case k::FloatOp::FOfInt:
                return from_integer(term, operands[0], type);
            case k::FloatOp::FNeg:
                return negation(term, operands[0], type);
            case k::FloatOp::FAdd:
                return sum(term, operands[0], operands[1], type);
            case k::FloatOp::FSub:
                return difference(term, operands[0], operands[1], type);
            case k::FloatOp::FMul:
                return product(term, operands[0], operands[1], type);
            case k::FloatOp::FDiv:
                return quotient(term, operands[0], operands[1], type);
            default:
                return std::nullopt;
        }
    }

    // SPEC: FLOAT-002. Monotonicity carries the two integer inequalities
    // through rounding. Even when two endpoints round to the same value,
    // no strict inequality or exact conversion is inferred.
    std::optional<Range> from_integer(const k::Term& term, const k::Term& operand, const k::Type& type) {
        auto bounds = search_.integer_bounds(operand);
        if (!bounds) {
            return std::nullopt;
        }
        const auto rounded = [&](const k::Term& endpoint) {
            return k::normalize(*search_.context, f1(k::FloatOp::FOfInt, type, endpoint), k::CoreLimits{});
        };
        auto low = rounded(bounds->low);
        auto high = rounded(bounds->high);
        if (!low || !high || !closed(*low) || !closed(*high)) {
            return std::nullopt;
        }
        auto below = apply(kFromInteger, type, {bounds->low, operand}, {std::move(bounds->below)}, bounds->type);
        auto above = apply(kFromInteger, type, {operand, bounds->high}, {std::move(bounds->above)}, bounds->type);
        return finish(term, type, *low, std::move(below), *high, std::move(above));
    }

    // `term`'s finiteness from its bounds, once both are finite literals.
    std::optional<Range> finish(const k::Term& term, const k::Type& type, const k::Term& lower,
                                std::optional<k::ProofTerm> below, const k::Term& upper,
                                std::optional<k::ProofTerm> above) {
        if (!below.has_value() || !above.has_value() || !holds(is1(f1(k::FloatOp::IsFinite, type, lower))) ||
            !holds(is1(f1(k::FloatOp::IsFinite, type, upper)))) {
            return std::nullopt;
        }
        const k::ProofTerm same = k::ProofTerm::reflexivity();
        std::optional<k::ProofTerm> finite = apply(kBetween, type, {lower, upper, term}, {same, same, *below, *above});
        if (!finite.has_value()) {
            return std::nullopt;
        }
        return Range{lower, std::move(*below), upper, std::move(*above), std::move(*finite)};
    }

    // The tightest literal bounds of `term`: those its operands give it, if
    // any, and those premises in scope state of it, among them a case taken.
    std::optional<Range> premised(const k::Term& term, const k::Type& type, std::optional<Range> base) {
        struct Side {
            std::optional<k::Term> bound;
            std::optional<k::ProofTerm> evidence;
        };
        Side lower;
        Side upper;
        if (base.has_value()) {
            lower = Side{base->lower, base->below};
            upper = Side{base->upper, base->above};
        }
        bool changed = false;
        const auto consider = [&](Side& side, const k::Term& bound, bool strict, const k::ProofTerm& evidence,
                                  bool is_lower) {
            if (!closed(bound)) {
                return;
            }
            if (side.bound.has_value()) {
                const k::Term& held = *side.bound;
                const bool tighter = is_lower ? holds_lt(held, bound, type) : holds_lt(bound, held, type);
                if (!tighter) {
                    return;
                }
            }
            std::optional<k::ProofTerm> weak = evidence;
            if (strict) {
                weak = is_lower ? apply(kLtToLe, type, {bound, term}, {evidence})
                                : apply(kLtToLe, type, {term, bound}, {evidence});
            }
            if (weak.has_value()) {
                side = Side{bound, std::move(weak)};
                changed = true;
            }
        };
        // Follow only positive order facts, in one direction at a time.
        // A failed floating comparison may have seen NaN and cannot be
        // reversed. A visited term already has a path to the same endpoint.
        for (const bool below : {true, false}) {
            struct Path {
                k::Term end;
                std::optional<k::ProofTerm> proof;
            };
            std::vector<Path> paths{{term, std::nullopt}};
            for (std::size_t next = 0; next < paths.size() && uses_ < kMaxRowUses; ++next) {
                const Path path = paths[next];
                for (const auto& [proposition, evidence] : available_) {
                    const auto* stated = comparison(proposition);
                    if (!stated || stated->type != type || stated->arguments[below ? 1 : 0] != path.end) {
                        continue;
                    }
                    const auto& end = stated->arguments[below ? 0 : 1];
                    if (std::ranges::contains(paths, end, &Path::end)) {
                        continue;
                    }
                    const bool strict = stated->op == k::FloatOp::FLt;
                    if (!path.proof && closed(end)) {
                        consider(below ? lower : upper, end, strict, evidence, below);
                        continue;
                    }
                    std::optional<k::ProofTerm> edge = evidence;
                    if (strict) {
                        edge = apply(kLtToLe, type, stated->arguments, {evidence});
                    }
                    if (path.proof) {
                        edge = below ? chain(type, end, path.end, term, std::move(edge), path.proof)
                                     : chain(type, term, path.end, end, path.proof, std::move(edge));
                    }
                    if (edge && closed(end)) {
                        consider(below ? lower : upper, end, false, *edge, below);
                    } else if (edge && paths.size() < 32) {
                        paths.push_back({end, std::move(edge)});
                    }
                }
            }
        }
        if (!lower.bound.has_value() || !upper.bound.has_value()) {
            return std::nullopt;
        }
        if (!changed) {
            return base;
        }
        return finish(term, type, *lower.bound, lower.evidence, *upper.bound, upper.evidence);
    }

    std::optional<Range> negation(const k::Term& term, const k::Term& operand, const k::Type& type) {
        const std::optional<Range> inner = range(operand, type);
        if (!inner.has_value()) {
            return std::nullopt;
        }
        return finish(term, type, f1(k::FloatOp::FNeg, type, inner->upper),
                      apply(kFneg, type, {operand, inner->upper}, {inner->above}),
                      f1(k::FloatOp::FNeg, type, inner->lower),
                      apply(kFneg, type, {inner->lower, operand}, {inner->below}));
    }

    // A monotonicity row at `x`, `y` and `z`: each finite, `extras`, and
    // `x <= y`.
    std::optional<k::ProofTerm> monotone(std::uint32_t row, const k::Type& type, const k::Term& x, const k::Term& y,
                                         const k::Term& z, const Range& at_x, const Range& at_y, const Range& at_z,
                                         std::vector<k::ProofTerm> extras, const k::ProofTerm& ordered) {
        std::vector<k::ProofTerm> premises{at_x.finite, at_y.finite, at_z.finite};
        for (k::ProofTerm& extra : extras) {
            premises.push_back(std::move(extra));
        }
        premises.push_back(ordered);
        return apply(row, type, {x, y, z}, std::move(premises));
    }

    std::optional<Range> literal(const k::Term& term, const k::Type& type) {
        return closed(term) ? range(term, type) : std::nullopt;
    }

    std::optional<Range> sum(const k::Term& term, const k::Term& a, const k::Term& b, const k::Type& type) {
        const std::optional<Range> ra = range(a, type);
        const std::optional<Range> rb = range(b, type);
        if (!ra.has_value() || !rb.has_value()) {
            return std::nullopt;
        }
        const std::optional<Range> lo_a = literal(ra->lower, type);
        const std::optional<Range> lo_b = literal(rb->lower, type);
        const std::optional<Range> hi_a = literal(ra->upper, type);
        const std::optional<Range> hi_b = literal(rb->upper, type);
        if (!lo_a || !lo_b || !hi_a || !hi_b) {
            return std::nullopt;
        }
        const k::Term lower = f2(k::FloatOp::FAdd, type, ra->lower, rb->lower);
        const k::Term low_middle = f2(k::FloatOp::FAdd, type, a, rb->lower);
        const k::Term upper = f2(k::FloatOp::FAdd, type, ra->upper, rb->upper);
        const k::Term high_middle = f2(k::FloatOp::FAdd, type, a, rb->upper);
        return finish(term, type, lower,
                      chain(type, lower, low_middle, term,
                            monotone(kFaddLeft, type, ra->lower, a, rb->lower, *lo_a, *ra, *lo_b, {}, ra->below),
                            monotone(kFaddRight, type, rb->lower, b, a, *lo_b, *rb, *ra, {}, rb->below)),
                      upper,
                      chain(type, term, high_middle, upper,
                            monotone(kFaddRight, type, b, rb->upper, a, *rb, *hi_b, *ra, {}, rb->above),
                            monotone(kFaddLeft, type, a, ra->upper, rb->upper, *ra, *hi_a, *hi_b, {}, ra->above)));
    }

    std::optional<Range> difference(const k::Term& term, const k::Term& a, const k::Term& b, const k::Type& type) {
        const std::optional<Range> ra = range(a, type);
        const std::optional<Range> rb = range(b, type);
        if (!ra.has_value() || !rb.has_value()) {
            return std::nullopt;
        }
        const std::optional<Range> lo_a = literal(ra->lower, type);
        const std::optional<Range> lo_b = literal(rb->lower, type);
        const std::optional<Range> hi_a = literal(ra->upper, type);
        const std::optional<Range> hi_b = literal(rb->upper, type);
        if (!lo_a || !lo_b || !hi_a || !hi_b) {
            return std::nullopt;
        }
        const k::Term lower = f2(k::FloatOp::FSub, type, ra->lower, rb->upper);
        const k::Term low_middle = f2(k::FloatOp::FSub, type, a, rb->upper);
        const k::Term upper = f2(k::FloatOp::FSub, type, ra->upper, rb->lower);
        const k::Term high_middle = f2(k::FloatOp::FSub, type, a, rb->lower);
        return finish(term, type, lower,
                      chain(type, lower, low_middle, term,
                            monotone(kFsubLeft, type, ra->lower, a, rb->upper, *lo_a, *ra, *hi_b, {}, ra->below),
                            monotone(kFsubRight, type, b, rb->upper, a, *rb, *hi_b, *ra, {}, rb->above)),
                      upper,
                      chain(type, term, high_middle, upper,
                            monotone(kFsubRight, type, rb->lower, b, a, *lo_b, *rb, *ra, {}, rb->below),
                            monotone(kFsubLeft, type, a, ra->upper, rb->lower, *ra, *hi_a, *lo_b, {}, ra->above)));
    }

    // A literal bound of `term` decides its sign.
    std::optional<Sign> sign(const k::Term& term, const Range& bounded, const k::Type& type) {
        const k::Term origin = zero(type);
        const k::ProofTerm same = k::ProofTerm::reflexivity();
        if (holds_le(origin, bounded.lower, type)) {
            if (closed(term)) {
                return Sign{true, same};
            }
            std::optional<k::ProofTerm> evidence = chain(type, origin, bounded.lower, term, same, bounded.below);
            return evidence ? std::optional{Sign{true, std::move(*evidence)}} : std::nullopt;
        }
        if (holds_le(bounded.upper, origin, type)) {
            if (closed(term)) {
                return Sign{false, same};
            }
            std::optional<k::ProofTerm> evidence = chain(type, term, bounded.upper, origin, bounded.above, same);
            return evidence ? std::optional{Sign{false, std::move(*evidence)}} : std::nullopt;
        }
        return std::nullopt;
    }

    // A literal bound of `term` past zero decides its sign strictly: `0 < term`
    // where positive, `term < 0` where negative.
    std::optional<Sign> strict_sign(const k::Term& term, const Range& bounded, const k::Type& type) {
        const k::Term origin = zero(type);
        const k::ProofTerm same = k::ProofTerm::reflexivity();
        const auto signed_by = [](bool positive, std::optional<k::ProofTerm> evidence) {
            return evidence ? std::optional{Sign{positive, std::move(*evidence)}} : std::nullopt;
        };
        if (holds_lt(origin, bounded.lower, type)) {
            return closed(term)
                       ? Sign{true, same}
                       : signed_by(true, apply(kLtLe, type, {origin, bounded.lower, term}, {same, bounded.below}));
        }
        if (holds_lt(bounded.upper, origin, type)) {
            return closed(term)
                       ? Sign{false, same}
                       : signed_by(false, apply(kLeLt, type, {term, bounded.upper, origin}, {bounded.above, same}));
        }
        return std::nullopt;
    }

    // `op(fixed, v)`, or `op(v, fixed)` where `fixed_left` is false, between
    // its values at `v`'s bounds, by a monotonicity row in `v`.
    std::optional<Between> vary(std::uint32_t row, bool increasing, k::FloatOp op, bool fixed_left,
                                const k::Term& fixed, const Range& at_fixed, const k::Term& varied,
                                const Range& at_varied, std::vector<k::ProofTerm> first_extras,
                                std::vector<k::ProofTerm> second_extras, const k::Type& type) {
        const auto at = [&](const k::Term& operand) {
            return fixed_left ? f2(op, type, fixed, operand) : f2(op, type, operand, fixed);
        };
        const std::optional<Range> low = literal(at_varied.lower, type);
        const std::optional<Range> high = literal(at_varied.upper, type);
        if (!low || !high) {
            return std::nullopt;
        }
        std::optional<k::ProofTerm> first = monotone(row, type, at_varied.lower, varied, fixed, *low, at_varied,
                                                     at_fixed, std::move(first_extras), at_varied.below);
        std::optional<k::ProofTerm> second = monotone(row, type, varied, at_varied.upper, fixed, at_varied, *high,
                                                      at_fixed, std::move(second_extras), at_varied.above);
        if (!first || !second) {
            return std::nullopt;
        }
        if (increasing) {
            return Between{at(at_varied.lower), at_varied.lower, std::move(*first),
                           at(at_varied.upper), at_varied.upper, std::move(*second)};
        }
        return Between{at(at_varied.upper), at_varied.upper, std::move(*second),
                       at(at_varied.lower), at_varied.lower, std::move(*first)};
    }

    // `x * y` between literals, one operand's sign fixing the other's
    // direction, then each bound's literal operand fixing its own.
    std::optional<Range> product(const k::Term& term, const k::Term& a, const k::Term& b, const k::Type& type) {
        const std::optional<Range> ra = range(a, type);
        const std::optional<Range> rb = range(b, type);
        if (!ra.has_value() || !rb.has_value()) {
            return std::nullopt;
        }
        const auto scaled = [&](const k::Term& fixed, const Range& at_fixed, bool fixed_left, const k::Term& varied,
                                const Range& at_varied) -> std::optional<Between> {
            const std::optional<Sign> sense = sign(fixed, at_fixed, type);
            if (!sense.has_value()) {
                return std::nullopt;
            }
            const std::uint32_t row = fixed_left ? (sense->nonnegative ? kFmulRight : kFmulRightNeg)
                                                 : (sense->nonnegative ? kFmulLeft : kFmulLeftNeg);
            return vary(row, sense->nonnegative, k::FloatOp::FMul, fixed_left, fixed, at_fixed, varied, at_varied,
                        {sense->evidence}, {sense->evidence}, type);
        };
        const bool right_signed = sign(b, *rb, type).has_value();
        if (!right_signed && !sign(a, *ra, type).has_value()) {
            note_cases(b, *rb, type);
            return std::nullopt;
        }
        // The signed operand is held, the other varied to its literal bounds,
        // and each bound's literal is then held while the signed one varies.
        const k::Term& held = right_signed ? b : a;
        const Range& at_held = right_signed ? *rb : *ra;
        const k::Term& moved = right_signed ? a : b;
        const Range& at_moved = right_signed ? *ra : *rb;
        const std::optional<Between> outer = scaled(held, at_held, !right_signed, moved, at_moved);
        if (!outer.has_value()) {
            return std::nullopt;
        }
        const std::optional<Range> low_at = literal(outer->low_at, type);
        const std::optional<Range> high_at = literal(outer->high_at, type);
        if (!low_at || !high_at) {
            return std::nullopt;
        }
        const std::optional<Between> low = scaled(outer->low_at, *low_at, right_signed, held, at_held);
        const std::optional<Between> high = scaled(outer->high_at, *high_at, right_signed, held, at_held);
        if (!low || !high) {
            return std::nullopt;
        }
        return finish(term, type, low->low,
                      chain(type, low->low, outer->low, term, low->low_evidence, outer->low_evidence), high->high,
                      chain(type, term, outer->high, high->high, outer->high_evidence, high->high_evidence));
    }

    // `x / y` between literals for a divisor of one strict sign.
    std::optional<Range> quotient(const k::Term& term, const k::Term& a, const k::Term& b, const k::Type& type) {
        const std::optional<Range> ra = range(a, type);
        const std::optional<Range> rb = range(b, type);
        if (!ra.has_value() || !rb.has_value()) {
            return std::nullopt;
        }
        const std::optional<Sign> divisor = strict_sign(b, *rb, type);
        if (!divisor.has_value()) {
            return std::nullopt;
        }
        const bool positive = divisor->nonnegative;
        const std::optional<Between> outer =
            vary(positive ? kFdivLeft : kFdivLeftNeg, positive, k::FloatOp::FDiv, false, b, *rb, a, *ra,
                 {divisor->evidence}, {divisor->evidence}, type);
        if (!outer.has_value()) {
            return std::nullopt;
        }
        // `c / y` for a literal `c`, between its values at `y`'s bounds. Each
        // row asks one bound of `y`'s strict sign, the literal one of which
        // the kernel's evaluation decides.
        const k::Term origin = zero(type);
        const k::ProofTerm same = k::ProofTerm::reflexivity();
        const bool bound_signed = positive ? holds_lt(origin, rb->lower, type) : holds_lt(rb->upper, origin, type);
        const auto over = [&](const k::Term& numerator) -> std::optional<Between> {
            const std::optional<Range> at_numerator = literal(numerator, type);
            const std::optional<Sign> sense = at_numerator ? sign(numerator, *at_numerator, type) : std::nullopt;
            if (!sense.has_value() || !bound_signed) {
                return std::nullopt;
            }
            const std::uint32_t row = positive ? (sense->nonnegative ? kFdivPositive : kFdivPosNonpos)
                                               : (sense->nonnegative ? kFdivNegative : kFdivNegNonpos);
            // Rows 45 and 46 ask the lesser divisor positive, 47 and 48 the
            // greater negative: the literal bound in one use, `y` in the other.
            std::vector<k::ProofTerm> first{same, positive ? same : divisor->evidence};
            std::vector<k::ProofTerm> second{same, positive ? divisor->evidence : same};
            return vary(row, !sense->nonnegative, k::FloatOp::FDiv, true, numerator, *at_numerator, b, *rb,
                        std::move(first), std::move(second), type);
        };
        const std::optional<Between> low = over(outer->low_at);
        const std::optional<Between> high = over(outer->high_at);
        if (!low || !high) {
            return std::nullopt;
        }
        return finish(term, type, low->low,
                      chain(type, low->low, outer->low, term, low->low_evidence, outer->low_evidence), high->high,
                      chain(type, term, outer->high, high->high, outer->high_evidence, high->high_evidence));
    }

    // Where neither operand of a product has a sign its bounds decide, the
    // goal may be taken by cases on one's: `y <= 0` or `0 <= y`, by row 19
    // for a finite `y`.
    void note_cases(const k::Term& operand, const Range& bounded, const k::Type& type) {
        if (cases_.has_value()) {
            return;
        }
        const k::Term origin = zero(type);
        std::optional<k::ProofTerm> not_nan = apply(kNotNan, type, {operand}, {bounded.finite});
        if (!not_nan.has_value()) {
            return;
        }
        std::optional<k::ProofTerm> total =
            apply(kTotal, type, {operand, origin}, {std::move(*not_nan), k::ProofTerm::reflexivity()});
        if (!total.has_value()) {
            return;
        }
        cases_ = FloatCases{k::Proposition::disjunction(is1(f2(k::FloatOp::FLe, type, operand, origin)),
                                                        is1(f2(k::FloatOp::FLe, type, origin, operand))),
                            std::move(*total)};
    }

    // `a < b`, from bounds that separate them.
    std::optional<k::ProofTerm> less(const k::Term& a, const k::Term& b, const k::Type& type) {
        const std::optional<Range> ra = range(a, type);
        const std::optional<Range> rb = range(b, type);
        if (!ra.has_value() || !rb.has_value()) {
            return std::nullopt;
        }
        const k::ProofTerm same = k::ProofTerm::reflexivity();
        if (holds_lt(ra->upper, rb->lower, type)) {
            std::optional<k::ProofTerm> right = apply(kLtLe, type, {ra->upper, rb->lower, b}, {same, rb->below});
            if (!right.has_value()) {
                return std::nullopt;
            }
            return apply(kLeLt, type, {a, ra->upper, b}, {ra->above, std::move(*right)});
        }
        return std::nullopt;
    }

    // `a <= b`, from bounds that order them.
    std::optional<k::ProofTerm> at_most(const k::Term& a, const k::Term& b, const k::Type& type) {
        const std::optional<Range> ra = range(a, type);
        const std::optional<Range> rb = range(b, type);
        if (!ra.has_value() || !rb.has_value() || !holds_le(ra->upper, rb->lower, type)) {
            return std::nullopt;
        }
        return chain(type, a, rb->lower, b,
                     chain(type, a, ra->upper, rb->lower, ra->above, k::ProofTerm::reflexivity()), rb->below);
    }

    const FloatSearch& search_;
    Available available_;
    std::vector<std::pair<k::Term, std::optional<Range>>> ranges_;
    std::optional<FloatCases> cases_;
    std::size_t uses_ = 0;
};

bool decidable(const k::FloatPrim& operation) {
    switch (operation.op) {
        case k::FloatOp::IsFinite:
        case k::FloatOp::IsInf:
        case k::FloatOp::IsNan:
            return operation.arguments.size() == 1;
        case k::FloatOp::FLt:
        case k::FloatOp::FLe:
        case k::FloatOp::FEq:
            return operation.arguments.size() == 2;
        default:
            return false;
    }
}

void atoms(const k::Term& term, std::vector<k::Term>& found) {
    if (const auto* operation = std::get_if<k::FloatPrim>(&term.node)) {
        if (operation->type.is_float() && decidable(*operation) && !closed(term) &&
            std::ranges::find(found, term) == found.end()) {
            found.push_back(term);
        }
        for (const k::Term& argument : operation->arguments) {
            atoms(argument, found);
        }
    } else if (const auto* primitive = std::get_if<k::Prim>(&term.node)) {
        for (const k::Term& argument : primitive->arguments) {
            atoms(argument, found);
        }
    }
}

void atoms(const k::Proposition& proposition, std::vector<k::Term>& found) {
    if (const auto* equality = std::get_if<k::Eq>(&proposition.node)) {
        atoms(equality->lhs, found);
        atoms(equality->rhs, found);
    } else if (const auto* sides = std::get_if<k::And>(&proposition.node)) {
        atoms(*sides->left, found);
        atoms(*sides->right, found);
    } else if (const auto* either = std::get_if<k::Or>(&proposition.node)) {
        atoms(*either->left, found);
        atoms(*either->right, found);
    }
}

} // namespace

FloatDecisions float_decisions(const k::Proposition& goal, const FloatSearch& search) {
    std::vector<k::Term> found;
    atoms(goal, found);
    FloatDecisions decisions;
    if (found.empty()) {
        return decisions;
    }
    Bounds bounds(search);
    for (const k::Term& atom : found) {
        if (std::optional<FloatDecision> decided = bounds.decide(atom)) {
            decisions.decided.push_back(std::move(*decided));
        }
    }
    decisions.cases = bounds.cases();
    return decisions;
}

std::optional<k::ProofTerm> float_cases(const k::Proposition& goal, const std::optional<FloatCases>& cases,
                                        const FloatSearch& search, FloatBudget& budget) {
    if (!cases.has_value() || budget.cases >= kMaxOpenCases) {
        return std::nullopt;
    }
    const auto& sides = std::get<k::Or>(cases->disjunction.node);
    ++budget.cases;
    std::optional<k::ProofTerm> left = search.prove(k::Proposition::implication(*sides.left, goal));
    std::optional<k::ProofTerm> right =
        left ? search.prove(k::Proposition::implication(*sides.right, goal)) : std::nullopt;
    --budget.cases;
    if (!right.has_value()) {
        return std::nullopt;
    }
    return k::ProofTerm::disjunction_elimination(cases->disjunction, cases->evidence, std::move(*left),
                                                 std::move(*right));
}

} // namespace cppl::automation
