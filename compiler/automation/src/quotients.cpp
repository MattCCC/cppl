#include "quotients.hpp"

#include "cppl/kernel/context.hpp"
#include "cppl/kernel/integer_facts.hpp"
#include "cppl/kernel/proof.hpp"
#include "cppl/kernel/proposition.hpp"
#include "cppl/kernel/term.hpp"
#include "cppl/kernel/types.hpp"
#include "nonlinear_detail.hpp"

#include <algorithm>
#include <cstddef>
#include <cstdint>
#include <initializer_list>
#include <optional>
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

// A truncated quotient by a divisor that is not a literal, at a signed machine
// type, as a normal term mentions it.
struct Quotient {
    k::IntType type;
    k::Term dividend;
    k::Term divisor;
    k::Term term;
};

bool signed_machine(const k::IntType& type) {
    return k::is_machine(type) && type.signedness == k::Signedness::Signed;
}

void collect(const k::Term& term, std::vector<Quotient>& found) {
    if (const auto* primitive = std::get_if<k::Prim>(&term.node)) {
        if (primitive->op == k::PrimOp::Quotient && primitive->arguments.size() == 2 &&
            signed_machine(primitive->type) && !std::holds_alternative<k::Literal>(primitive->arguments[1].node) &&
            std::ranges::none_of(found, [&](const Quotient& known) { return known.term == term; })) {
            found.push_back(Quotient{primitive->type, primitive->arguments[0], primitive->arguments[1], term});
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

std::optional<k::Term> normal(const k::Context& context, const k::Term& term) {
    auto normalized = k::normalize(context, term, k::CoreLimits{});
    if (!normalized) {
        return std::nullopt;
    }
    return std::move(*normalized);
}

void collect(const k::Context& context, const k::Proposition& proposition, std::vector<Quotient>& found) {
    const auto* equality = std::get_if<k::Eq>(&proposition.node);
    if (equality == nullptr || !equality->type.is_integer()) {
        return;
    }
    for (const k::Term* side : {&equality->lhs, &equality->rhs}) {
        if (const auto normalized = normal(context, *side)) {
            collect(*normalized, found);
        }
    }
}

// The operands of a goal `mul_fits(p, q) == 1` at a signed machine type,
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
    if (primitive == nullptr || one == nullptr || one->value != 1 || primitive->op != k::PrimOp::MulFits ||
        primitive->arguments.size() != 2 || !signed_machine(primitive->type) ||
        std::ranges::any_of(primitive->arguments,
                            [](const k::Term& operand) { return std::holds_alternative<k::Literal>(operand.node); })) {
        return std::nullopt;
    }
    return std::pair{primitive->type, std::pair{primitive->arguments[0], primitive->arguments[1]}};
}

class Search {
  public:
    Search(const k::Context& context, std::span<const k::Type> binders, std::span<const k::ArithmeticFact> facts)
        : context_(context),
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
            detail::apply(context_, binders_, facts_, *statement, k::ProofTerm::int_fact(row, std::move(types)), at);
        if (!used) {
            return false;
        }
        if (std::ranges::none_of(facts_, [&](const Known& known) { return known.proposition == used->proposition; })) {
            facts_.push_back(std::move(*used));
        }
        return true;
    }

    // `factor * divisor` fits because `factor` lies between zero and
    // `quotient`, whose product with `divisor` fits.
    void toward_zero(const Quotient& quotient, const k::Term& factor) {
        if (!suppose(kProductUnlessLeast, quotient.type, {quotient.dividend, quotient.divisor}) &&
            !suppose(kProductUnlessMinusOne, quotient.type, {quotient.dividend, quotient.divisor})) {
            return;
        }
        if (!suppose(kTowardZeroNonnegative, quotient.type, {factor, quotient.term, quotient.divisor})) {
            suppose(kTowardZeroNonpositive, quotient.type, {factor, quotient.term, quotient.divisor});
        }
    }

    // A quotient by a divisor of at least 2 lies between zero and the quotient
    // by 2, which linear arithmetic bounds.
    void halved(const Quotient& quotient) {
        const k::Term two = k::Term::literal(quotient.type, 2);
        if (!suppose(kAntitoneNonnegative, quotient.type, {quotient.dividend, two, quotient.divisor})) {
            suppose(kAntitoneNonpositive, quotient.type, {quotient.dividend, two, quotient.divisor});
        }
    }

    [[nodiscard]] bool grew() const {
        return facts_.size() > given_;
    }

    [[nodiscard]] std::optional<k::ProofTerm> close(const k::Proposition& goal) const {
        return detail::linear(context_, binders_, facts_, goal);
    }

  private:
    const k::Context& context_;
    std::span<const k::Type> binders_;
    std::vector<Known> facts_;
    std::size_t given_ = 0;
};

} // namespace

std::optional<kernel::ProofTerm> quotient_evidence(const kernel::Context& context,
                                                   std::span<const kernel::Type> binders,
                                                   std::span<const kernel::ArithmeticFact> facts,
                                                   const kernel::Proposition& goal) {
    const auto* equality = std::get_if<k::Eq>(&goal.node);
    if ((equality == nullptr || !equality->type.is_integer()) && !std::holds_alternative<k::Falsity>(goal.node)) {
        return std::nullopt;
    }
    std::vector<Quotient> quotients;
    collect(context, goal, quotients);
    for (const k::ArithmeticFact& fact : facts) {
        collect(context, fact.proposition, quotients);
    }
    if (quotients.empty()) {
        return std::nullopt;
    }
    if (quotients.size() > kMaxQuotients) {
        quotients.resize(kMaxQuotients);
    }
    Search search(context, binders, facts);
    if (const auto product = product_goal(context, goal)) {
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
        }
    }
    for (const Quotient& quotient : quotients) {
        search.halved(quotient);
    }
    if (!search.grew()) {
        return std::nullopt;
    }
    return search.close(goal);
}

} // namespace cppl::automation
