#include "cppl/resource/terms.hpp"

#include "cppl/kernel/proposition.hpp"
#include "cppl/kernel/term.hpp"
#include "cppl/kernel/types.hpp"

#include <optional>
#include <utility>
#include <variant>

namespace cppl::resource {
namespace {

bool foldable(kernel::Wide value) {
    return value <= kFoldBound && value >= -kFoldBound;
}

kernel::Proposition holds(kernel::PrimOp op, const kernel::Term& left, const kernel::Term& right) {
    return kernel::Proposition::equality(kernel::Type{kernel::kBoolean},
                                         kernel::Term::primitive(op, kernel::kMathInteger, {left, right}),
                                         kernel::Term::literal(kernel::kBoolean, 1));
}

} // namespace

kernel::Term integer(kernel::Wide value) {
    return kernel::Term::literal(kernel::kMathInteger, value);
}

std::optional<kernel::Wide> integer_value(const kernel::Term& term) {
    const auto* literal = std::get_if<kernel::Literal>(&term.node);
    if (literal == nullptr || literal->type != kernel::kMathInteger) {
        return std::nullopt;
    }
    return literal->value;
}

kernel::Term plus(kernel::Term left, kernel::Term right) {
    const auto lhs = integer_value(left);
    const auto rhs = integer_value(right);
    if (lhs && rhs && foldable(*lhs) && foldable(*rhs)) {
        return integer(*lhs + *rhs);
    }
    if (rhs && *rhs == 0) {
        return left;
    }
    if (lhs && *lhs == 0) {
        return right;
    }
    return kernel::Term::primitive(kernel::PrimOp::AddWrap, kernel::kMathInteger, {std::move(left), std::move(right)});
}

kernel::Term times(kernel::Term left, kernel::Term right) {
    const auto lhs = integer_value(left);
    const auto rhs = integer_value(right);
    if (lhs && rhs && foldable(*lhs) && foldable(*rhs)) {
        return integer(*lhs * *rhs);
    }
    if (rhs && *rhs == 1) {
        return left;
    }
    if (lhs && *lhs == 1) {
        return right;
    }
    return kernel::Term::primitive(kernel::PrimOp::MulWrap, kernel::kMathInteger, {std::move(left), std::move(right)});
}

kernel::Proposition at_most(const kernel::Term& left, const kernel::Term& right) {
    return holds(kernel::PrimOp::LessEqual, left, right);
}

kernel::Proposition below(const kernel::Term& left, const kernel::Term& right) {
    return holds(kernel::PrimOp::Less, left, right);
}

kernel::Proposition equal(const kernel::Term& left, const kernel::Term& right) {
    return kernel::Proposition::equality(kernel::Type{kernel::kMathInteger}, left, right);
}

std::optional<kernel::Proposition> owe_at_most(const kernel::Term& left, const kernel::Term& right) {
    if (left == right) {
        return std::nullopt;
    }
    const auto lhs = integer_value(left);
    const auto rhs = integer_value(right);
    if (lhs && rhs && *lhs <= *rhs) {
        return std::nullopt;
    }
    return at_most(left, right);
}

std::optional<kernel::Proposition> owe_below(const kernel::Term& left, const kernel::Term& right) {
    const auto lhs = integer_value(left);
    const auto rhs = integer_value(right);
    if (lhs && rhs && *lhs < *rhs) {
        return std::nullopt;
    }
    return below(left, right);
}

std::optional<kernel::Proposition> owe_equal(const kernel::Term& left, const kernel::Term& right) {
    if (left == right) {
        return std::nullopt;
    }
    return equal(left, right);
}

} // namespace cppl::resource
