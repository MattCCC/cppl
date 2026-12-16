#pragma once

#include "cppl/kernel/context.hpp"
#include "cppl/kernel/proof.hpp"
#include "cppl/kernel/proposition.hpp"
#include "cppl/kernel/term.hpp"
#include "cppl/kernel/types.hpp"

#include <cstddef>
#include <cstdint>
#include <optional>
#include <utility>
#include <vector>

namespace cppl::automation {

// `lower <= term <= upper` for literal bounds, with the evidence for each and
// for the term's finiteness. A strict premise is read as its `<=`: an order a
// strict premise gives is followed strictly by `FloatOrders` (float_order.hpp).
struct FloatRange {
    kernel::Term lower;
    kernel::ProofTerm below;
    kernel::Term upper;
    kernel::ProofTerm above;
    kernel::ProofTerm finite;
};

// The premises in scope and each side of a conjunction among them, with the
// evidence that reaches it; what a comparison or a classification comes to
// where one states a truth value equal to it and another what that value is; and
// what either states of a floating value where one states another formally equal
// to it.
using FloatPremises = std::vector<std::pair<kernel::Proposition, kernel::ProofTerm>>;

// `premises`, the oldest first, as their hypotheses reach them.
[[nodiscard]] FloatPremises float_premises(const std::vector<kernel::Proposition>& premises);

// The literal a truth value is stated equal to.
[[nodiscard]] kernel::Term truth(bool value);

// `term == true` and `term == false`, as the rows of the table state them.
[[nodiscard]] kernel::Proposition is_true(kernel::Term term);
[[nodiscard]] kernel::Proposition is_false(kernel::Term term);

// An operation of the core on one floating value, and on two.
[[nodiscard]] kernel::Term float_operation(kernel::FloatOp op, const kernel::Type& type, kernel::Term operand);
[[nodiscard]] kernel::Term float_operation(kernel::FloatOp op, const kernel::Type& type, kernel::Term lhs,
                                           kernel::Term rhs);

// Whether `term` is built of float literals alone, so the kernel's evaluation
// decides any comparison of it.
[[nodiscard]] bool closed_float(const kernel::Term& term);

// Whether `term` is a truth value of floating operands: a classification of
// one or a comparison of two.
[[nodiscard]] bool is_float_test(const kernel::Term& term);

// The comparison `a < b` or `a <= b` a premise states to hold, if it states one.
[[nodiscard]] const kernel::FloatPrim* stated_float_order(const kernel::Proposition& proposition);

// One search's instances of the rows of the kernel's float lemma table
// (KERNEL.md 11), bounded in number. A row is used only as the kernel states
// it, and the kernel checks each instance with the rest of the evidence.
class FloatLemmas {
  public:
    explicit FloatLemmas(const kernel::Context& context) : context_(context) {}

    // Whether the kernel's evaluation decides `proposition`, a closed one, to
    // hold, and so `lhs <= rhs` and `lhs < rhs`.
    [[nodiscard]] bool holds(const kernel::Proposition& proposition) const;
    [[nodiscard]] bool holds_le(const kernel::Term& lhs, const kernel::Term& rhs, const kernel::Type& type) const;
    [[nodiscard]] bool holds_lt(const kernel::Term& lhs, const kernel::Term& rhs, const kernel::Type& type) const;

    // Row `row` at `type`, instantiated at `arguments`, the outermost
    // quantifier's first, and applied to `premises` in order. Nothing where
    // the table has no such row, or the rows of this search are spent.
    [[nodiscard]] std::optional<kernel::ProofTerm> apply(std::uint32_t row, const kernel::Type& type,
                                                         const std::vector<kernel::Term>& arguments,
                                                         std::vector<kernel::ProofTerm> premises,
                                                         std::optional<kernel::IntType> source = std::nullopt);

    [[nodiscard]] bool spent() const;

  private:
    const kernel::Context& context_;
    std::size_t uses_ = 0;
};

} // namespace cppl::automation
