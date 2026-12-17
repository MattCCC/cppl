#pragma once

#include "cppl/kernel/proof.hpp"
#include "cppl/kernel/term.hpp"
#include "cppl/kernel/types.hpp"
#include "float_lemmas.hpp"

#include <cstddef>
#include <functional>
#include <optional>
#include <utility>
#include <vector>

namespace cppl::automation {

// A truth value of floating operands -- a classification of a term that is not
// a literal, or a comparison of one -- and what it equals, by `evidence`: a
// literal, or the same classification of the operand a negation has.
struct FloatDecision {
    kernel::Term atom;
    kernel::Term value;
    kernel::ProofTerm evidence;
};

// Comparisons of floating values decided by following the orders in scope from
// one operand to the other, through terms no literal bounds (KERNEL.md 11).
//
// An order holds of two numbers only, so `b <= a` excludes `a < b` and `b < a`
// excludes `a <= b`. A failed comparison gives the reverse order only after
// both operands are proved to be numbers.
// Every step is a row instance the kernel checks with the rest.
class FloatOrders {
  public:
    using Ranged = std::function<std::optional<FloatRange>(const kernel::Term&, const kernel::Type&)>;

    FloatOrders(FloatLemmas& lemmas, const FloatPremises& premises, Ranged ranged)
        : lemmas_(lemmas),
          premises_(premises),
          ranged_(std::move(ranged)) {}

    // The orders derived from comparisons. Only the second pass asks for
    // ranges that may themselves depend on the first pass.
    [[nodiscard]] FloatPremises learned(bool computed);

    // What `atom`, a comparison, equals where the orders in scope decide it.
    [[nodiscard]] std::optional<FloatDecision> decide(const kernel::Term& atom);

    // That `atom`, `a < b` or `a <= b`, is false, where the orders in scope put `b`
    // first. They may state `atom` as well: no value is then in all of them.
    [[nodiscard]] std::optional<FloatDecision> refute(const kernel::Term& atom);

    // What `atom`, a classification, equals where a premise decides it, or the
    // classification of `x` it equals where it is of `-x`.
    [[nodiscard]] std::optional<FloatDecision> classify(const kernel::Term& atom);

  private:
    // `from <= to`, or `from < to` where strict.
    struct Order {
        bool strict = false;
        kernel::ProofTerm evidence;
    };

    // A term reached from the one a search begins at, by `last` from the
    // place `previous` in the list of those reached.
    struct Reached {
        kernel::Term end;
        bool strict = false;
        std::size_t previous = 0;
        std::optional<Order> last;
    };

    struct Step {
        kernel::Term end;
        Order order;
    };

    std::optional<Order> path(const kernel::Term& from, const kernel::Term& to, bool strict, const kernel::Type& type);
    std::vector<Step> steps_from(const kernel::Term& from, const kernel::Term& to, const kernel::Type& type);
    std::optional<Order> joined(const std::vector<Reached>& reached, std::size_t last, const kernel::Type& type);
    std::optional<kernel::ProofTerm> not_nan(const kernel::Term& term, const kernel::Type& type, bool computed = true);
    std::optional<kernel::ProofTerm> equals_itself_at_most(const kernel::Term& term, const kernel::Type& type);

    FloatLemmas& lemmas_;
    const FloatPremises& premises_;
    Ranged ranged_;
};

} // namespace cppl::automation
