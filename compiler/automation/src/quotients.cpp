#include "quotients.hpp"

#include "cppl/kernel/arithmetic.hpp"
#include "cppl/kernel/check.hpp"
#include "cppl/kernel/context.hpp"
#include "cppl/kernel/integer_facts.hpp"
#include "cppl/kernel/proof.hpp"
#include "cppl/kernel/proposition.hpp"
#include "cppl/kernel/substitution.hpp"
#include "cppl/kernel/term.hpp"
#include "cppl/kernel/types.hpp"
#include "evidence_size.hpp"
#include "lemma_rows.hpp"
#include "nonlinear_detail.hpp"
#include "refuter.hpp"

#include <algorithm>
#include <cstddef>
#include <cstdint>
#include <initializer_list>
#include <iterator>
#include <optional>
#include <ranges>
#include <span>
#include <utility>
#include <variant>
#include <vector>

namespace cppl::automation {

namespace {

namespace k = kernel;
using detail::Known;

// The rows of the integer lemma table this search instantiates
// (kernel/src/int_facts.cpp, formal/rocq/IntFacts.v).
constexpr std::uint32_t kProductUnlessLeast = 0;
constexpr std::uint32_t kProductUnlessMinusOne = 1;
constexpr std::uint32_t kTowardZeroNonnegative = 2;
constexpr std::uint32_t kTowardZeroNonpositive = 3;
constexpr std::uint32_t kAntitoneNonnegative = 4;
constexpr std::uint32_t kAntitoneNonpositive = 5;

// Each quotient costs a few lemma instances and their linear steps, so a goal
// mentioning many does not grow the search without end.
constexpr std::size_t kMaxQuotients = 6;
// Literal divisors one quotient is compared with.
constexpr std::size_t kMaxDivisors = 12;

// A truncated quotient by an unknown divisor in a normal term.
struct Quotient {
    k::IntType type;
    k::Term dividend;
    k::Term divisor;
    k::Term term;
};

bool signed_machine(const k::IntType& type) {
    return k::is_machine(type) && type.signedness == k::Signedness::Signed;
}

// A value divided by itself: the row that states its quotient or remainder.
struct SelfDivision {
    std::uint32_t row = 0;
    k::IntType type;
    k::Term operand;
};

// Record where the reconstruction identity may help while traversing the
// normal terms. A product can have the quotient on either side.
struct Uses {
    bool has_quotient = false;
    bool collect_products = false;
    bool collect_literals = false;
    std::vector<k::Term> products;
    std::vector<k::Term> remainders;
    std::vector<k::Term> factors;
    std::vector<Quotient> literal_quotients;
    std::vector<SelfDivision> selves;

    [[nodiscard]] bool mentions(const Quotient& quotient) const {
        return std::ranges::contains(factors, quotient.term) ||
               std::ranges::contains(remainders, k::Term::primitive(k::PrimOp::Remainder, quotient.type,
                                                                    {quotient.dividend, quotient.divisor}));
    }
};

void collect(const k::Term& term, std::vector<Quotient>& found, Uses& uses) {
    if (const auto* primitive = std::get_if<k::Prim>(&term.node)) {
        uses.has_quotient |= primitive->op == k::PrimOp::Quotient;
        if (uses.collect_products && primitive->op == k::PrimOp::MulWrap && primitive->arguments.size() == 2 &&
            uses.products.size() < kMaxQuotients && !std::holds_alternative<k::Literal>(primitive->arguments[0].node)) {
            uses.products.push_back(term);
        }
        if (primitive->op == k::PrimOp::Quotient && primitive->arguments.size() == 2 &&
            k::is_supported(primitive->type)) {
            const auto* divisor = std::get_if<k::Literal>(&primitive->arguments[1].node);
            auto& out = divisor ? uses.literal_quotients : found;
            if ((!divisor ||
                 (uses.collect_literals && k::literal_integer(*divisor) > 0 && out.size() < kMaxDivisors)) &&
                std::ranges::none_of(out, [&](const Quotient& known) { return known.term == term; })) {
                out.push_back(Quotient{primitive->type, primitive->arguments[0], primitive->arguments[1], term});
            }
        }
        if (primitive->op == k::PrimOp::Remainder) {
            uses.remainders.push_back(term);
        }
        if ((primitive->op == k::PrimOp::Quotient || primitive->op == k::PrimOp::Remainder) &&
            primitive->arguments.size() == 2 && primitive->arguments[0] == primitive->arguments[1] &&
            !std::holds_alternative<k::Literal>(primitive->arguments[0].node) && k::is_supported(primitive->type) &&
            uses.selves.size() < kMaxQuotients) {
            const std::uint32_t row = primitive->op == k::PrimOp::Quotient ? rows::quot_self : rows::rem_self;
            if (std::ranges::none_of(uses.selves, [&](const SelfDivision& known) {
                    return known.row == row && known.type == primitive->type &&
                           known.operand == primitive->arguments[0];
                })) {
                uses.selves.push_back(SelfDivision{row, primitive->type, primitive->arguments[0]});
            }
        }
        for (const k::Term& argument : primitive->arguments) {
            if (primitive->op == k::PrimOp::MulWrap) {
                const auto* factor = std::get_if<k::Prim>(&argument.node);
                if (factor && factor->op == k::PrimOp::Quotient) {
                    uses.factors.push_back(argument);
                }
            }
            collect(argument, found, uses);
        }
    } else if (const auto* call = std::get_if<k::Call>(&term.node)) {
        for (const k::Term& argument : call->arguments) {
            collect(argument, found, uses);
        }
    } else if (const auto* projection = std::get_if<k::Projection>(&term.node)) {
        for (const k::Term& argument : projection->arguments) {
            collect(argument, found, uses);
        }
    } else if (const auto* element = std::get_if<k::Element>(&term.node)) {
        for (const k::Term& argument : element->arguments) {
            collect(argument, found, uses);
        }
    }
}

std::optional<k::Term> normal(const k::Context& context, const k::Term& term) {
    auto normalized = k::normalize(context, term, k::CoreLimits{});
    if (!normalized) {
        return std::nullopt;
    }
    return std::move(*normalized);
}

// The same, remembered by the search that asks.
std::optional<k::Term> normal(Refuter& refuter, const k::Term& term) {
    auto normalized = refuter.normal(term);
    if (!normalized) {
        return std::nullopt;
    }
    return std::move(*normalized);
}

// `source` is a context, or the refuter of a search.
template <class Source>
void collect(Source& source, const k::Proposition& proposition, std::vector<Quotient>& found, Uses& uses) {
    const auto* equality = std::get_if<k::Eq>(&proposition.node);
    if (equality == nullptr || !equality->type.is_integer()) {
        return;
    }
    for (const k::Term* side : {&equality->lhs, &equality->rhs}) {
        if (const auto normalized = normal(source, *side)) {
            collect(*normalized, found, uses);
        }
    }
}

// The operands of a goal `mul_fits(p, q) == 1` at a machine type,
// neither a literal, in normal form.
std::optional<std::pair<k::IntType, std::pair<k::Term, k::Term>>> product_goal(Refuter& refuter,
                                                                               const k::Proposition& goal) {
    const auto* equality = std::get_if<k::Eq>(&goal.node);
    if (equality == nullptr || !(equality->type == k::Type{k::kBoolean})) {
        return std::nullopt;
    }
    const auto lhs = normal(refuter, equality->lhs);
    const auto rhs = normal(refuter, equality->rhs);
    if (!lhs || !rhs) {
        return std::nullopt;
    }
    const auto* primitive = std::get_if<k::Prim>(&lhs->node);
    const auto* one = std::get_if<k::Literal>(&rhs->node);
    if (!one || (one->value != 0 && one->value != 1)) {
        return std::nullopt;
    }
    bool holds = one->value == 1;
    while (primitive && primitive->op == k::PrimOp::Not && primitive->arguments.size() == 1) {
        holds = !holds;
        primitive = std::get_if<k::Prim>(&primitive->arguments.front().node);
    }
    if (!holds || !primitive || primitive->op != k::PrimOp::MulFits || primitive->arguments.size() != 2 ||
        !k::is_machine(primitive->type) || std::ranges::any_of(primitive->arguments, [](const k::Term& operand) {
            return std::holds_alternative<k::Literal>(operand.node);
        })) {
        return std::nullopt;
    }
    return std::pair{primitive->type, std::pair{primitive->arguments[0], primitive->arguments[1]}};
}

class Search {
  public:
    Search(Refuter& refuter, std::span<const k::Type> binders, std::span<const k::ArithmeticFact> facts)
        : refuter_(refuter),
          binders_(binders) {
        for (const k::ArithmeticFact& fact : facts) {
            facts_.push_back(Known{fact.proposition, *fact.evidence});
        }
        given_ = facts_.size();
    }

    // Row `row` at `type`, used at `arguments` with every premise established
    // by a linear step; its conclusion becomes a fact.
    bool suppose(std::uint32_t row, const k::IntType& type, std::initializer_list<k::Term> arguments) {
        std::vector<k::Type> types{k::Type{type}};
        const std::optional<k::Proposition> statement = k::int_row(row, types);
        if (!statement) {
            return false;
        }
        const std::vector<k::Term> at(arguments);
        auto used =
            detail::apply(refuter_, binders_, facts_, *statement, k::ProofTerm::int_fact(row, std::move(types)), at);
        if (!used) {
            return false;
        }
        if (std::ranges::any_of(facts_, [&](const Known& known) { return known.proposition == used->proposition; })) {
            return true;
        }
        if (!kept_.take(used->evidence.size())) {
            return false;
        }
        facts_.push_back(std::move(*used));
        return true;
    }

    // The unsigned instance needs no premise. Each signed instance excludes
    // one of the two operands of the exceptional division.
    bool quotient_product(const Quotient& quotient) {
        const auto args = {quotient.dividend, quotient.divisor};
        return suppose(kProductUnlessLeast, quotient.type, args) ||
               suppose(kProductUnlessMinusOne, quotient.type, args) ||
               suppose(rows::quot_mul_fits_unsigned, quotient.type, args);
    }

    // At q = x / d = 0, the product in the reconstruction identity is
    // zero even for an unknown d. Prove q = 0 in this branch, substitute
    // it in q * d = 0, then let the usual remainder bounds constrain x.
    bool zero_product(const Quotient& q) {
        const k::Type type{q.type};
        const auto zero = k::Term::literal(q.type, 0);
        auto equal = close(k::Proposition::equality(type, q.term, zero));
        if (!equal || !suppose(rows::quot_rem, q.type, {q.dividend, q.divisor})) {
            return false;
        }
        const auto product = [&](const k::Term& factor, const k::Term& divisor) {
            return k::Proposition::equality(type, detail::times(q.type, factor, divisor), zero);
        };
        auto motive = product(detail::variable(0), k::shift(q.divisor, 1));
        auto proof = k::ProofTerm::equality_elimination(type, q.term, zero, std::move(motive), std::move(*equal),
                                                        k::ProofTerm::reflexivity());
        if (!kept_.take(evidence_size(proof, kMaxKeptEvidence))) {
            return false;
        }
        facts_.push_back(Known{product(q.term, q.divisor), std::move(proof)});
        return true;
    }

    // Once the full product fits, replacing one factor with a value between
    // it and zero preserves representability.
    void smaller(const k::IntType& type, const k::Term& factor, const k::Term& limit, const k::Term& other) {
        const auto args = {factor, limit, other};
        if (!suppose(kTowardZeroNonnegative, type, args) && !suppose(kTowardZeroNonpositive, type, args)) {
            suppose(rows::mul_fits_smaller, type, args);
        }
    }

    void toward_zero(const Quotient& quotient, const k::Term& factor) {
        smaller(quotient.type, factor, quotient.term, quotient.divisor);
    }

    void toward_divisor(const Quotient& quotient, const k::Term& factor) {
        smaller(quotient.type, factor, quotient.divisor, quotient.term);
    }

    // Compares `quotient` with the quotients of its dividend by other divisors,
    // by the row for the dividend's sign, in both directions. In addition
    // to the goal's divisors, use the closest established literal bounds.
    void compare_divisors(const Quotient& quotient, std::span<const Quotient> all, std::span<const Quotient> targets) {
        const k::IntType& type = quotient.type;
        const std::optional<std::uint32_t> row = antitone(quotient);
        if (!row) {
            return;
        }
        const auto established = [&](const k::Term& lhs, const k::Term& rhs) {
            return follows_order(type, lhs, rhs);
        };
        const auto ordered = [&](const k::Term& lesser, const k::Term& greater) {
            return facts_.size() < k::CoreLimits{}.max_arithmetic_facts &&
                   suppose(*row, type, {quotient.dividend, lesser, greater});
        };
        // SPEC: ARITH-007. A divisor in the goal need not occur in a premise.
        // Apply the signed or unsigned row at that divisor directly.
        for (const Quotient& target : targets) {
            if (target.type == type && target.dividend == quotient.dividend) {
                ordered(target.divisor, quotient.divisor);
                ordered(quotient.divisor, target.divisor);
            }
        }
        // A literal at most the divisor is so with every lesser one, and one at
        // least it with every greater.
        const std::vector<k::Wide> literals = divisors(type);
        const auto above = std::ranges::partition_point(
            literals, [&](k::Wide value) { return established(k::Term::literal(type, value), quotient.divisor); });
        if (above != literals.begin()) {
            ordered(k::Term::literal(type, *std::prev(above)), quotient.divisor);
        }
        if (established(k::Term::literal(type, 1), quotient.divisor)) {
            const auto least = std::ranges::partition_point(
                literals, [&](k::Wide value) { return !established(quotient.divisor, k::Term::literal(type, value)); });
            if (least != literals.end()) {
                ordered(quotient.divisor, k::Term::literal(type, *least));
            }
        }
        for (const Quotient& other : all) {
            if (other.type == type && other.dividend == quotient.dividend && other.divisor != quotient.divisor) {
                ordered(other.divisor, quotient.divisor);
                ordered(quotient.divisor, other.divisor);
            }
        }
    }

    // Keeps `quotient` on its dividend's side of zero, where the quotient by
    // the greatest value of its type lies.
    bool keep_sign(const Quotient& quotient) {
        if (!signed_machine(quotient.type)) {
            return false;
        }
        const std::optional<std::uint32_t> row = antitone(quotient);
        return row && facts_.size() < k::CoreLimits{}.max_arithmetic_facts &&
               suppose(*row, quotient.type,
                       {quotient.dividend, quotient.divisor,
                        k::Term::literal(quotient.type, k::maximum_value(quotient.type))});
    }

    [[nodiscard]] bool grew() const {
        return facts_.size() > given_;
    }

    [[nodiscard]] std::optional<k::ProofTerm> close(const k::Proposition& goal) const {
        return detail::linear(refuter_, binders_, facts_, goal);
    }

  private:
    [[nodiscard]] bool follows_order(const k::IntType& type, const k::Term& lhs, const k::Term& rhs) const {
        return detail::follows(refuter_, binders_, facts_, detail::at_most(type, lhs, rhs));
    }

    // The row ordering the quotients of `quotient`'s dividend, by the sign
    // shown for it.
    [[nodiscard]] std::optional<std::uint32_t> antitone(const Quotient& quotient) const {
        if (quotient.type.signedness == k::Signedness::Unsigned) {
            return rows::quot_antitone_unsigned;
        }
        if (k::is_machine(quotient.type) && k::maximum_value(quotient.type) < 1) {
            return std::nullopt;
        }
        const k::Term zero = k::Term::literal(quotient.type, 0);
        if (follows_order(quotient.type, zero, quotient.dividend)) {
            return kAntitoneNonnegative;
        }
        if (follows_order(quotient.type, quotient.dividend, zero)) {
            return kAntitoneNonpositive;
        }
        return std::nullopt;
    }

    // The literal divisors a quotient at `type` is compared with, the least
    // first: small powers of two, and the positive literals the facts compare
    // with, which can bound a divisor more tightly.
    [[nodiscard]] std::vector<k::Wide> divisors(const k::IntType& type) const {
        std::vector<k::Wide> found;
        const auto offer = [&](k::Wide value) {
            if (value > 0 && k::is_representable(type, value) && found.size() < kMaxDivisors &&
                !std::ranges::contains(found, value)) {
                found.push_back(value);
            }
        };
        for (const int value : {1, 2, 3, 4, 8, 16, 32, 64}) {
            offer(value);
        }
        for (const Known& known : facts_) {
            const auto* equality = std::get_if<k::Eq>(&known.proposition.node);
            if (equality == nullptr) {
                continue;
            }
            for (const k::Term* side : {&equality->lhs, &equality->rhs}) {
                const auto normalized = normal(refuter_, *side);
                if (!normalized) {
                    continue;
                }
                if (const auto* literal = std::get_if<k::Literal>(&normalized->node)) {
                    offer(literal->value);
                } else if (const auto* primitive = std::get_if<k::Prim>(&normalized->node)) {
                    for (const k::Term& operand : primitive->arguments) {
                        if (const auto* compared = std::get_if<k::Literal>(&operand.node)) {
                            offer(compared->value);
                        }
                    }
                }
            }
        }
        std::ranges::sort(found);
        return found;
    }

    Refuter& refuter_;
    std::span<const k::Type> binders_;
    std::vector<Known> facts_;
    std::size_t given_ = 0;
    EvidenceBudget kept_{kMaxKeptEvidence};
};

// SPEC: ARITH-006, ARITH-007, ARITH-008. A guard a <= MAX / b establishes
// representability for 0 <= a and 0 < b. To prove the sign of a*b as
// well, split b into power-of-two intervals. The signed lower limit and
// its guard MIN / b <= a <= 0 use the same argument with reversed order.
// An unsigned product bounded by a signed target's maximum also admits
// a direct comparison with the product of the quotient and the divisor.
class GuardedProduct {
  public:
    GuardedProduct(Refuter& refuter, k::IntType type, k::Wide limit, std::optional<k::Wide> upper = std::nullopt)
        : refuter_(refuter),
          type_(type),
          limit_(limit),
          upper_(upper),
          lemmas_(refuter) {}

    [[nodiscard]] std::optional<k::ProofTerm> prove(std::span<const k::Type> binders,
                                                    std::span<const k::ArithmeticFact> facts,
                                                    const k::Proposition& goal, const k::Term& a, const k::Term& b) {
        std::vector<Known> known;
        std::vector<k::Proposition> premises;
        for (const auto& fact : facts) {
            known.push_back({fact.proposition, *fact.evidence});
            premises.push_back(fact.proposition);
        }
        // Build a closed lemma only if its premises hold and its conclusion
        // would suffice. These probes are never used as evidence.
        const auto unit = limit_ < 0 ? -1 : 1;
        if (signed_machine(type_) && detail::follows(refuter_, binders, known, toward(number(unit), a))) {
            edge_ = unit;
        }
        for (const auto& premise : guards(a, b)) {
            if (!detail::follows(refuter_, binders, known, premise)) {
                return std::nullopt;
            }
        }
        premises.push_back(conclusion(a, b));
        if (!refuter_.refute(binders, premises, goal)) {
            return std::nullopt;
        }
        path_ = guards(x_, y_);
        const unsigned bits = signed_machine(type_) ? type_.width - 1 : type_.width;
        auto proof = intervals(0, bits);
        if (!proof) {
            return std::nullopt;
        }
        auto statement = conclusion(x_, y_);
        for (const auto& guard : std::views::reverse(path_)) {
            statement = k::Proposition::implication(guard, std::move(statement));
            proof = k::ProofTerm::implication_introduction(guard, std::move(*proof));
        }
        for (const auto& binder : local_) {
            statement = k::Proposition::for_all(binder, std::move(statement));
            proof = k::ProofTerm::forall_introduction(binder, std::move(*proof));
        }
        if (!k::check(refuter_.context(), statement, *proof, k::CoreLimits{})) {
            return std::nullopt;
        }
        const k::Term arguments[] = {a, b};
        auto applied = detail::apply(refuter_, binders, known, statement, std::move(*proof), arguments);
        if (!applied) {
            return std::nullopt;
        }
        known.push_back(std::move(*applied));
        return detail::linear(refuter_, binders, known, goal);
    }

  private:
    k::Term number(k::Wide n) const {
        return detail::literal(type_, n);
    }
    k::Term quotient(const k::Term& b) const {
        return k::Term::primitive(k::PrimOp::Quotient, type_, {number(limit_), b});
    }
    k::Proposition toward(const k::Term& a, const k::Term& b) const {
        return limit_ < 0 ? detail::at_most(type_, b, a) : detail::at_most(type_, a, b);
    }
    std::vector<k::Proposition> guards(const k::Term& a, const k::Term& b) const {
        return {detail::at_most(type_, number(1), b), toward(number(edge_), a), toward(a, quotient(b))};
    }
    k::Proposition conclusion(const k::Term& a, const k::Term& b) const {
        if (upper_) {
            return detail::at_most(type_, a, k::Term::primitive(k::PrimOp::Quotient, type_, {number(*upper_), b}));
        }
        if (!signed_machine(type_)) {
            return detail::at_most(type_, detail::times(type_, a, b), number(limit_));
        }
        return toward(number(edge_), detail::times(type_, a, b));
    }
    template <class Left, class Right>
    std::optional<k::ProofTerm> cases(const k::Term& condition, Left left, Right right) {
        path_.push_back(k::predicate(condition, true));
        auto yes = left();
        path_.back() = k::predicate(condition, false);
        auto no = yes ? right() : std::nullopt;
        path_.pop_back();
        if (!yes || !no) {
            return std::nullopt;
        }
        return k::ProofTerm::conditional_elimination(
            k::Type{k::kBoolean}, condition, k::Term::literal(k::kBoolean, 1), k::Term::literal(k::kBoolean, 0),
            k::shift(conclusion(x_, y_), 1),
            k::ProofTerm::implication_introduction(k::predicate(condition, true), std::move(*yes)),
            k::ProofTerm::implication_introduction(k::predicate(condition, false), std::move(*no)));
    }
    std::optional<k::ProofTerm> intervals(unsigned first, unsigned last) {
        if (last - first > 1) {
            const auto middle = first + (last - first) / 2;
            auto condition = k::Term::primitive(k::PrimOp::Less, type_, {y_, number(k::Wide{1} << middle)});
            return cases(condition, [&] { return intervals(first, middle); }, [&] { return intervals(middle, last); });
        }
        const auto d = k::Wide{1} << first;
        if (!signed_machine(type_)) {
            auto result = unsigned_interval(d);
            if (!result || !kept_.take(evidence_size(*result, kMaxKeptEvidence + 1))) {
                return std::nullopt;
            }
            return result;
        }
        // For d <= b < 2d, |q| <= 2L where q = limit/b and
        // L = 2^(width-2)/d. All products through L fit.
        const auto bound = k::Wide{1} << (type_.width - 2 - first);
        // Share the induction proof between the two branches by implication
        // elimination. Each branch cites it one hypothesis below its guard.
        const auto* ordered = lemmas_.ordered({type_, limit_ < 0 ? -bound : 0, limit_ < 0 ? 0 : bound, 2 * d - 1});
        if (!ordered) {
            return std::nullopt;
        }
        const auto condition = k::Term::primitive(k::PrimOp::LessEqual, type_,
                                                  limit_ < 0 ? std::vector<k::Term>{number(-bound), x_}
                                                             : std::vector<k::Term>{x_, number(bound)});
        path_.push_back(ordered->statement);
        auto body = cases(condition, [&] { return leaf(d, false); }, [&] { return leaf(d, true); });
        path_.pop_back();
        if (!body) {
            return std::nullopt;
        }
        auto result = k::ProofTerm::implication_elimination(
            k::Proposition::implication(ordered->statement, conclusion(x_, y_)),
            k::ProofTerm::implication_introduction(ordered->statement, std::move(*body)), ordered->proof);
        if (!kept_.take(evidence_size(result, kMaxKeptEvidence + 1))) {
            return std::nullopt;
        }
        return result;
    }

    std::optional<k::ProofTerm> unsigned_interval(k::Wide d) {
        if (!upper_) {
            return leaf(d, false);
        }
        // Compare two quotients with the same divisor. In the first
        // branch the comparison is the hypothesis. In the second,
        // upper/b + 1 <= a <= limit/b leads to a contradiction.
        const auto condition = std::get<k::Eq>(conclusion(x_, y_).node).lhs;
        return cases(
            condition, [] { return std::optional{k::ProofTerm::hypothesis(k::HypothesisIndex{0})}; },
            [&] { return leaf(d, false); });
    }

    std::optional<k::ProofTerm> leaf(k::Wide d, bool far) {
        std::vector<Known> known;
        for (const auto& premise : std::views::reverse(path_)) {
            known.push_back(
                {premise, k::ProofTerm::hypothesis(k::HypothesisIndex{static_cast<std::uint32_t>(known.size())})});
        }
        const auto row = [&](std::uint32_t id, std::initializer_list<k::Term> args) {
            const k::Type t{type_};
            const auto statement = k::int_row(id, std::span{&t, 1});
            if (!statement) {
                return false;
            }
            auto fact = detail::apply(refuter_, local_, known, *statement, k::ProofTerm::int_fact(id, {t}), args);
            if (!fact) {
                return false;
            }
            known.push_back(std::move(*fact));
            return true;
        };
        const bool negative = limit_ < 0;
        if (far || !signed_machine(type_)) {
            const auto antitone = !signed_machine(type_) ? rows::quot_antitone_unsigned
                                                         : (negative ? kAntitoneNonpositive : kAntitoneNonnegative);
            if (!row(antitone, {number(limit_), number(d), y_}) || !row(rows::quot_rem, {number(limit_), y_})) {
                return std::nullopt;
            }
        }
        const auto finish = [&](const k::Proposition& statement, k::ProofTerm proof, const k::Term& low,
                                const k::Term& high) -> std::optional<k::ProofTerm> {
            const k::Term args[] = {y_, low, high};
            auto order = detail::apply(refuter_, local_, known, statement, std::move(proof), args);
            if (!order) {
                return std::nullopt;
            }
            known.push_back(std::move(*order));
            return detail::linear(refuter_, local_, known, conclusion(x_, y_));
        };
        // When the unsigned limit is at most half the maximum,
        // (2d-1)*(limit/d) fits for every interval. Thus b*a <= b*q
        // follows by monotonicity on that rectangle. Reconstruction
        // and 0 <= remainder <= limit give b*q <= limit.
        if (!signed_machine(type_)) {
            if (upper_) {
                if (auto closed = detail::linear(refuter_, local_, known, conclusion(x_, y_))) {
                    return closed;
                }
                if (!row(rows::quot_rem, {number(*upper_), y_})) {
                    return std::nullopt;
                }
            }
            const auto* ordered = lemmas_.ordered({type_, 0, k::divide(limit_, d), 2 * d - 1});
            if (!ordered) {
                return std::nullopt;
            }
            if (upper_) {
                // (upper/b + 1)*b exceeds upper, but cannot exceed
                // (limit/b)*b. Both products fit on this interval.
                const auto p = k::Term::primitive(k::PrimOp::Quotient, type_, {number(*upper_), y_});
                const auto successor = k::Term::primitive(k::PrimOp::AddWrap, type_, {p, number(1)});
                return finish(ordered->statement, ordered->proof, successor, quotient(y_));
            }
            return finish(ordered->statement, ordered->proof, x_, quotient(y_));
        }
        // On the far side use s = q-a+sign(limit), with 1 <= |s| <= L.
        // For MAX, b <= s*b, so a*b = MAX - rem + b - s*b lies
        // between zero and MAX. For MIN reverse signs throughout.
        const auto edge = number(far ? (negative ? -1 : 1) : edge_);
        const auto value =
            far ? k::Term::primitive(k::PrimOp::AddWrap, type_, {detail::minus(type_, quotient(y_), x_), edge}) : x_;
        const auto& ordered = known[1];
        return finish(ordered.proposition, ordered.evidence.proof(), negative ? value : edge, negative ? edge : value);
    }

    Refuter& refuter_;
    k::IntType type_;
    k::Wide limit_;
    std::optional<k::Wide> upper_;
    k::Wide edge_ = 0;
    detail::Lemmas lemmas_;
    const k::Type local_[2] = {k::Type{type_}, k::Type{type_}};
    const k::Term x_ = detail::variable(1);
    const k::Term y_ = detail::variable(0);
    std::vector<k::Proposition> path_;
    EvidenceBudget kept_{kMaxKeptEvidence};
};

} // namespace

std::optional<kernel::ProofTerm> quotient_evidence(Refuter& refuter, std::span<const kernel::Type> binders,
                                                   std::span<const kernel::ArithmeticFact> facts,
                                                   const kernel::Proposition& goal) {
    const auto* equality = std::get_if<k::Eq>(&goal.node);
    if ((equality == nullptr || !equality->type.is_integer()) && !std::holds_alternative<k::Falsity>(goal.node)) {
        return std::nullopt;
    }
    std::vector<Quotient> quotients;
    Uses goal_uses;
    goal_uses.collect_products = true;
    goal_uses.collect_literals = true;
    Uses fact_uses;
    fact_uses.collect_products = true;
    collect(refuter, goal, quotients, goal_uses);
    const auto goal_count = std::min(quotients.size(), kMaxQuotients);
    for (const k::ArithmeticFact& fact : facts) {
        collect(refuter, fact.proposition, quotients, fact_uses);
    }
    if (quotients.empty() && goal_uses.selves.empty() && fact_uses.selves.empty()) {
        return std::nullopt;
    }
    if (quotients.size() > kMaxQuotients) {
        quotients.resize(kMaxQuotients);
    }
    Search search(refuter, binders, facts);
    // SPEC: ARITH-007. A value divided by itself leaves no remainder, and its
    // quotient is 1 where a linear step shows the value is not 0.
    for (const Uses* uses : {&goal_uses, &fact_uses}) {
        for (const SelfDivision& self : uses->selves) {
            search.suppose(self.row, self.type, {self.operand});
        }
    }
    for (const Quotient& quotient : quotients) {
        search.quotient_product(quotient);
    }
    if (const auto product = product_goal(refuter, goal)) {
        const auto& [type, operands] = *product;
        for (const Quotient& quotient : quotients) {
            if (!(quotient.type == type)) {
                continue;
            }
            if (quotient.divisor == operands.first) {
                search.toward_zero(quotient, operands.second);
            }
            if (quotient.divisor == operands.second) {
                search.toward_zero(quotient, operands.first);
            }
            if (quotient.term == operands.first) {
                search.toward_divisor(quotient, operands.second);
            }
            if (quotient.term == operands.second) {
                search.toward_divisor(quotient, operands.first);
            }
        }
    }
    for (const Quotient& quotient : quotients) {
        search.compare_divisors(quotient, quotients, goal_uses.literal_quotients);
    }
    if (auto closed = search.grew() ? search.close(goal) : std::nullopt) {
        return closed;
    }
    // Keep wrapping identities out of the signed search unless they are
    // relevant. Starting afresh also leaves room for their linear evidence.
    const bool in_goal = std::ranges::any_of(quotients, [&](const Quotient& q) { return goal_uses.mentions(q); });
    const auto reconstruct = [&]() -> std::optional<k::ProofTerm> {
        Search identities(refuter, binders, facts);
        for (const Quotient& q : quotients) {
            if (goal_uses.mentions(q) || fact_uses.mentions(q)) {
                identities.suppose(rows::quot_rem, q.type, {q.dividend, q.divisor});
            }
        }
        return identities.grew() ? identities.close(goal) : std::nullopt;
    };
    if (in_goal) {
        if (auto closed = reconstruct()) {
            return closed;
        }
    }
    bool signs = false;
    for (const Quotient& quotient : quotients) {
        signs = search.keep_sign(quotient) || signs;
    }
    if (auto closed = signs ? search.close(goal) : std::nullopt) {
        return closed;
    }
    if (!in_goal && std::ranges::any_of(quotients, [&](const Quotient& q) { return fact_uses.mentions(q); })) {
        if (auto closed = reconstruct()) {
            return closed;
        }
    }
    // Linear arithmetic can establish q = 0 for an unknown divisor only
    // from a fact mentioning the quotient (or inconsistent premises).
    if (!fact_uses.has_quotient && goal_count < 2) {
        return std::nullopt;
    }
    if (fact_uses.has_quotient) {
        Search zeros(refuter, binders, facts);
        for (const Quotient& q : quotients) {
            if (zeros.zero_product(q)) {
                if (auto closed = zeros.close(goal)) {
                    return closed;
                }
            }
        }
    }
    for (auto& term : fact_uses.products) {
        if (!std::ranges::contains(goal_uses.products, term)) {
            goal_uses.products.push_back(std::move(term));
        }
    }
    for (const Quotient& q : quotients) {
        const auto* dividend = std::get_if<k::Literal>(&q.dividend.node);
        if (!dividend || !k::is_machine(q.type) || q.type.width < 2) {
            continue;
        }
        const auto limit = k::literal_integer(*dividend);
        if (signed_machine(q.type) ? limit != k::maximum_value(q.type) && limit != k::minimum_value(q.type)
                                   : limit < 1 || limit > k::maximum_value(q.type) / 2) {
            continue;
        }
        // An earlier verified call can supply the product as a fact
        // about its post-state. Its bounds use the same path evidence.
        for (const auto& term : goal_uses.products) {
            const auto& op = std::get<k::Prim>(term.node);
            if (op.type != q.type || !std::ranges::contains(op.arguments, q.divisor)) {
                continue;
            }
            const auto& other = op.arguments[op.arguments.front() == q.divisor ? 1 : 0];
            GuardedProduct guard(refuter, q.type, limit);
            if (auto closed = guard.prove(binders, facts, goal, other, q.divisor)) {
                return closed;
            }
        }
        if (!signed_machine(q.type)) {
            for (const auto& target : std::span{quotients}.first(goal_count)) {
                const auto* larger = std::get_if<k::Literal>(&target.dividend.node);
                if (!larger || target.type != q.type || target.divisor != q.divisor) {
                    continue;
                }
                const auto upper = k::literal_integer(*larger);
                if (upper <= limit || upper > k::maximum_value(q.type) / 2) {
                    continue;
                }
                GuardedProduct compare(refuter, q.type, limit, upper);
                if (auto closed = compare.prove(binders, facts, goal, q.term, q.divisor)) {
                    return closed;
                }
            }
        }
    }
    return std::nullopt;
}

std::vector<std::pair<kernel::IntType, kernel::Term>> quotient_dividends(const kernel::Context& context,
                                                                         const kernel::Proposition& goal) {
    std::vector<Quotient> quotients;
    Uses uses;
    collect(context, goal, quotients, uses);
    std::vector<std::pair<k::IntType, k::Term>> found;
    for (Quotient& quotient : quotients) {
        if (quotient.type.signedness == k::Signedness::Signed &&
            !std::holds_alternative<k::Literal>(quotient.dividend.node) &&
            std::ranges::none_of(found, [&](const auto& known) { return known.second == quotient.dividend; })) {
            found.emplace_back(quotient.type, std::move(quotient.dividend));
        }
    }
    return found;
}

} // namespace cppl::automation
