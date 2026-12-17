#include "decidable_sides.hpp"

#include "cppl/kernel/proposition.hpp"
#include "cppl/kernel/term.hpp"
#include "cppl/kernel/types.hpp"
#include "float_lemmas.hpp"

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

// The widest machine type whose values this search will enumerate side by side.
//
// A resource threshold, not a semantic boundary. Every machine type is finite
// and its equality is decidable, so a wider type is no less decidable; covering
// one by enumeration just costs a case per value, which stops being worth
// constructing well before 2^32 of them. Raising this changes what the search
// spends, never what is true.
constexpr std::uint16_t kMaxEnumeratedWidth = 4;

// The most sides `decided_by_values` takes cases on, one at a time. A cost
// threshold of this search, as `kMaxEnumeratedWidth` is.
constexpr std::size_t kMaxValueSides = 16;

// The sides of a disjunction, flattened. Nesting associates to the right,
// so an enumeration of several values is a chain of them.
void sides_of(const k::Proposition& proposition, std::vector<const k::Proposition*>& found) {
    if (const auto* disjunction = std::get_if<k::Or>(&proposition.node)) {
        sides_of(*disjunction->left, found);
        sides_of(*disjunction->right, found);
        return;
    }
    found.push_back(&proposition);
}

// The two terms a proposition compares, when it is an order or equality
// between the same pair at the same type.
std::optional<std::pair<k::Term, k::Term>> compared_terms(const k::Proposition& proposition) {
    const auto* equality = std::get_if<k::Eq>(&proposition.node);
    if (equality == nullptr) {
        return std::nullopt;
    }
    if (equality->type == k::Type{k::kBoolean}) {
        for (const auto* side : {&equality->lhs, &equality->rhs}) {
            const auto* other = side == &equality->lhs ? &equality->rhs : &equality->lhs;
            const auto* literal = std::get_if<k::Literal>(&other->node);
            if (literal == nullptr || literal->value != 1) {
                continue;
            }
            if (const auto* primitive = std::get_if<k::Prim>(&side->node);
                primitive != nullptr && is_comparison(primitive->op) && primitive->arguments.size() == 2) {
                return std::pair{primitive->arguments[0], primitive->arguments[1]};
            }
        }
        return std::nullopt;
    }
    if (!equality->type.is_integer()) {
        return std::nullopt;
    }
    return std::pair{equality->lhs, equality->rhs};
}

// Whether the sides of `goal` are covered by the order of one pair of
// terms. Machine order is total and decided at every width, so no size
// threshold applies to this principle.
bool decided_by_order(const std::vector<const k::Proposition*>& sides) {
    std::optional<std::pair<k::Term, k::Term>> pair;
    for (const k::Proposition* side : sides) {
        const auto compared = compared_terms(*side);
        if (!compared || (pair && !(*compared == *pair))) {
            return false;
        }
        pair = compared;
    }
    return true;
}

// Whether the sides of `goal` name every value of one machine type: one
// term equated to a literal by each side, with a side per value.
//
// Capped at `kMaxEnumeratedWidth`, which is a cost threshold of this search
// and not a claim about decidability. A wider type is equally finite and
// its equality equally decidable; enumerating it is merely expensive.
bool decided_by_enumeration(const std::vector<const k::Proposition*>& sides) {
    std::optional<k::Term> subject;
    std::optional<k::IntType> type;
    for (const k::Proposition* side : sides) {
        const auto* equality = std::get_if<k::Eq>(&side->node);
        if (equality == nullptr || !equality->type.is_integer()) {
            return false;
        }
        const k::IntType& integer = equality->type.integer_type();
        if (!k::is_machine(integer) || integer.width > kMaxEnumeratedWidth || (type && !(integer == *type))) {
            return false;
        }
        type = integer;
        const bool literal_right = std::holds_alternative<k::Literal>(equality->rhs.node);
        const bool literal_left = std::holds_alternative<k::Literal>(equality->lhs.node);
        if (literal_right == literal_left) {
            return false;
        }
        const k::Term& value = literal_right ? equality->lhs : equality->rhs;
        if (subject && !(value == *subject)) {
            return false;
        }
        subject = value;
    }
    // The values must be distinct, so a side for each one covers the type.
    return type && sides.size() >= (std::size_t{1} << type->width);
}

// Whether the sides equate one machine term to distinct literals of its type,
// at any width: `m == 1 || m == 3 || m == 12`. Equality of machine integers is
// decided, so whether the term is each literal in turn is a case the machine
// settles; where it is none of them but the last, the last side has to follow
// from the premises and that failure, as `m <= 12` with `m` neither 1 nor 3
// does not give `m == 12`. No side is granted because the others fail.
bool decided_by_values(const std::vector<const k::Proposition*>& sides) {
    if (sides.size() > kMaxValueSides) {
        return false;
    }
    std::optional<k::Term> subject;
    std::optional<k::Type> type;
    std::vector<k::Wide> values;
    for (const k::Proposition* side : sides) {
        const auto* equality = std::get_if<k::Eq>(&side->node);
        if (equality == nullptr || !equality->type.is_integer() || !k::is_machine(equality->type.integer_type()) ||
            (type && !(equality->type == *type))) {
            return false;
        }
        type = equality->type;
        const auto* right = std::get_if<k::Literal>(&equality->rhs.node);
        const auto* left = std::get_if<k::Literal>(&equality->lhs.node);
        if ((right == nullptr) == (left == nullptr)) {
            return false;
        }
        const k::Term& value = right != nullptr ? equality->lhs : equality->rhs;
        const k::Wide literal = right != nullptr ? right->value : left->value;
        if ((subject && !(value == *subject)) || std::ranges::contains(values, literal)) {
            return false;
        }
        subject = value;
        values.push_back(literal);
    }
    return true;
}

// Whether the first side orders two machine terms. Machine order is total,
// so where that order fails its converse holds, and the rest of the goal
// has to follow from the converse: `b0 > 0 || (a == a0 && b == 0)` is
// proven where `b0 <= 0` gives the second side. Its sides need compare
// nothing in common.
//
// A floating test stated to hold can also be split by its Boolean result.
// Its false case preserves that result, including when a NaN is possible.
// For machine integers only an order is split this way. An equality, and a
// side stating that a comparison fails, are cases only where the
// principles above cover every side, so `x == 0 || x != 0` is still not
// built from a split the goal itself spells (`tests/e2e/disjunction.sh`).
bool decided_by_first_order(const std::vector<const k::Proposition*>& sides) {
    const auto* equality = std::get_if<k::Eq>(&sides.front()->node);
    if (equality == nullptr || !(equality->type == k::Type{k::kBoolean})) {
        return false;
    }
    const auto* literal = std::get_if<k::Literal>(&equality->rhs.node);
    const auto* primitive = std::get_if<k::Prim>(&equality->lhs.node);
    if (literal != nullptr && literal->value == 1 && is_float_test(equality->lhs)) {
        return true;
    }
    if (literal == nullptr || literal->value != 1 || primitive == nullptr || primitive->arguments.size() != 2) {
        return false;
    }
    switch (primitive->op) {
        case k::PrimOp::Less:
        case k::PrimOp::LessEqual:
        case k::PrimOp::Greater:
        case k::PrimOp::GreaterEqual:
            return true;
        default:
            return false;
    }
}

} // namespace

// Whether this search will construct a case analysis for `goal`, by some
// decidability principle it knows (`SPEC.md` 7.8).
//
// Each principle is checked against the goal's sides. New decidable relations should be
// added as further principles feeding this one decision, so that what the
// search will derive stays stated in a single place.
//
// This answers what the search *builds*, not what is decidable. A goal it
// declines is not thereby false or undecidable: a proof of the same goal
// arrived at another way is checked by the kernel on its own merits.
bool can_decide(const k::Proposition& goal, bool values) {
    std::vector<const k::Proposition*> sides;
    sides_of(goal, sides);
    if (sides.size() < 2) {
        return false;
    }
    if (values && decided_by_values(sides)) {
        return true;
    }
    return decided_by_order(sides) || decided_by_enumeration(sides) || decided_by_first_order(sides);
}

// The boolean term whose truth is exactly `proposition`, when the machine
// decides it: a comparison stated as `comparison == true`, or an equality
// of integers, which `Equal` decides. Anything else has no decision
// procedure here and no case analysis is offered for it.
std::optional<k::Term> decide(const k::Proposition& proposition) {
    const auto* equality = std::get_if<k::Eq>(&proposition.node);
    if (equality == nullptr || !equality->type.is_integer()) {
        return std::nullopt;
    }
    if (equality->type == k::Type{k::kBoolean}) {
        for (const auto* side : {&equality->lhs, &equality->rhs}) {
            const auto* other = side == &equality->lhs ? &equality->rhs : &equality->lhs;
            const auto* literal = std::get_if<k::Literal>(&other->node);
            if (literal == nullptr || literal->value != 1) {
                continue;
            }
            if (is_float_test(*side)) {
                return *side;
            }
            if (const auto* primitive = std::get_if<k::Prim>(&side->node);
                primitive != nullptr && is_comparison(primitive->op)) {
                return *side;
            }
        }
    }
    return k::Term::primitive(k::PrimOp::Equal, equality->type.integer_type(), {equality->lhs, equality->rhs});
}

} // namespace cppl::automation
