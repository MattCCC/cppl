#include "quotients.hpp"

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

// Record where the reconstruction identity may help while traversing the
// normal terms. A product can have the quotient on either side.
struct Uses {
    bool has_quotient = false;
    std::vector<k::Term> remainders;
    std::vector<k::Term> factors;

    [[nodiscard]] bool mentions(const Quotient& quotient) const {
        return std::ranges::contains(factors, quotient.term) ||
               std::ranges::contains(remainders, k::Term::primitive(k::PrimOp::Remainder, quotient.type,
                                                                    {quotient.dividend, quotient.divisor}));
    }
};

void collect(const k::Term& term, std::vector<Quotient>& found, Uses& uses) {
    if (const auto* primitive = std::get_if<k::Prim>(&term.node)) {
        uses.has_quotient |= primitive->op == k::PrimOp::Quotient;
        if (primitive->op == k::PrimOp::Quotient && primitive->arguments.size() == 2 &&
            k::is_supported(primitive->type) && !std::holds_alternative<k::Literal>(primitive->arguments[1].node) &&
            std::ranges::none_of(found, [&](const Quotient& known) { return known.term == term; })) {
            found.push_back(Quotient{primitive->type, primitive->arguments[0], primitive->arguments[1], term});
        }
        if (primitive->op == k::PrimOp::Remainder) {
            uses.remainders.push_back(term);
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

void collect(const k::Context& context, const k::Proposition& proposition, std::vector<Quotient>& found, Uses& uses) {
    const auto* equality = std::get_if<k::Eq>(&proposition.node);
    if (equality == nullptr || !equality->type.is_integer()) {
        return;
    }
    for (const k::Term* side : {&equality->lhs, &equality->rhs}) {
        if (const auto normalized = normal(context, *side)) {
            collect(*normalized, found, uses);
        }
    }
}

// The operands of a goal `mul_fits(p, q) == 1` at a machine type,
// neither a literal, in normal form.
std::optional<std::pair<k::IntType, std::pair<k::Term, k::Term>>> product_goal(const k::Context& context,
                                                                               const k::Proposition& goal) {
    const auto* equality = std::get_if<k::Eq>(&goal.node);
    if (equality == nullptr || !(equality->type == k::Type{k::kBoolean})) {
        return std::nullopt;
    }
    const auto lhs = normal(context, equality->lhs);
    const auto rhs = normal(context, equality->rhs);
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
    // by the row for the dividend's sign, in both directions. Of the literal
    // divisors only the greatest shown to be at most its own and the least
    // shown to be at least it are used: linear arithmetic orders the quotients
    // by two literals, so the rest follow from those. A signed one-bit type
    // has no positive literal at all.
    void compare_divisors(const Quotient& quotient, std::span<const Quotient> all) {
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
                const auto normalized = normal(refuter_.context(), *side);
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
    Uses fact_uses;
    collect(refuter.context(), goal, quotients, goal_uses);
    for (const k::ArithmeticFact& fact : facts) {
        collect(refuter.context(), fact.proposition, quotients, fact_uses);
    }
    if (quotients.empty()) {
        return std::nullopt;
    }
    if (quotients.size() > kMaxQuotients) {
        quotients.resize(kMaxQuotients);
    }
    Search search(refuter, binders, facts);
    for (const Quotient& quotient : quotients) {
        search.quotient_product(quotient);
    }
    if (const auto product = product_goal(refuter.context(), goal)) {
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
        search.compare_divisors(quotient, quotients);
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
    if (!fact_uses.has_quotient) {
        return std::nullopt;
    }
    Search zeros(refuter, binders, facts);
    for (const Quotient& q : quotients) {
        if (zeros.zero_product(q)) {
            if (auto closed = zeros.close(goal)) {
                return closed;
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
