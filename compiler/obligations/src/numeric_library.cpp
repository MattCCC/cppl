#include "numeric_library.hpp"

#include "cppl/kernel/proposition.hpp"
#include "cppl/kernel/term.hpp"
#include "cppl/kernel/types.hpp"
#include "cppl/obligations/contracts.hpp"
#include "cppl/source/representation.hpp"
#include "exact_counts.hpp"

#include <algorithm>
#include <cstddef>
#include <cstdint>
#include <optional>
#include <string>
#include <utility>
#include <vector>

// The summaries of the standard library's numeric functions (SPEC.md FLOAT-001,
// STDOBL-043), each what the standard's Returns element says and nothing past
// it.
//
// `std::isnan(x)`, `std::isinf(x)` and `std::isfinite(x)` are the core's own
// classifications of `x` ([c.math.fpclass]). A finite value lies between the
// least and the greatest of its format, which the summary of `isfinite` states
// as well: the core has no row that gives those bounds.
//
// `std::abs(x)` of a floating value is `x` or `-x`, whichever is not below zero,
// +0 of either zero, and a NaN of one; of an integer it is the same number
// without its sign, where its type holds that, which is owed ([c.math.abs]).
//
// `std::min`, `std::max` and `std::clamp` compare with `<`, which must order
// the values ([alg.min.max], [alg.clamp], [utility.arg.requirements]): two
// floating values are ordered where neither is a NaN, and only there is one at
// most the other. So each owes that the values are, in those terms.
namespace cppl::obligations::detail {

namespace {

using Op = source::LibraryOperation;
using K = source::RepresentationKind;

kernel::Type truth_type() {
    return kernel::Type{kernel::kBoolean};
}

kernel::Term variable(std::size_t binders, std::size_t position) {
    return kernel::Term::variable(kernel::parameter_reference(binders, position));
}

kernel::Proposition both(kernel::Proposition left, kernel::Proposition right) {
    return kernel::Proposition::conjunction(std::move(left), std::move(right));
}

kernel::Proposition either(kernel::Proposition left, kernel::Proposition right) {
    return kernel::Proposition::disjunction(std::move(left), std::move(right));
}

kernel::Proposition is(kernel::Term truth, bool value) {
    return kernel::Proposition::equality(truth_type(), std::move(truth),
                                         kernel::Term::literal(kernel::kBoolean, value ? 1 : 0));
}

// Floating values of one format.
class Values {
  public:
    explicit Values(const kernel::Type& type) : type_(type) {}

    [[nodiscard]] kernel::Proposition classified(kernel::FloatOp op, const kernel::Term& value, bool holds) const {
        return is(kernel::Term::float_primitive(op, type_, {value}), holds);
    }

    [[nodiscard]] kernel::Proposition less(const kernel::Term& lhs, const kernel::Term& rhs) const {
        return is(kernel::Term::float_primitive(kernel::FloatOp::FLt, type_, {lhs, rhs}), true);
    }

    [[nodiscard]] kernel::Proposition at_most(const kernel::Term& lhs, const kernel::Term& rhs) const {
        return is(kernel::Term::float_primitive(kernel::FloatOp::FLe, type_, {lhs, rhs}), true);
    }

    [[nodiscard]] kernel::Proposition equal(const kernel::Term& lhs, const kernel::Term& rhs) const {
        return is(kernel::Term::float_primitive(kernel::FloatOp::FEq, type_, {lhs, rhs}), true);
    }

    // That the two are one value, which `==` does not say of a NaN or a zero.
    [[nodiscard]] kernel::Proposition same(const kernel::Term& lhs, const kernel::Term& rhs) const {
        return kernel::Proposition::equality(type_, lhs, rhs);
    }

    // That neither is a NaN: one of them is at most the other.
    [[nodiscard]] kernel::Proposition ordered(const kernel::Term& lhs, const kernel::Term& rhs) const {
        return lhs == rhs ? at_most(lhs, rhs) : either(at_most(lhs, rhs), at_most(rhs, lhs));
    }

    [[nodiscard]] kernel::Term literal(std::uint64_t bits) const {
        return kernel::Term::float_literal(format(), bits);
    }

    // The greatest finite value of the format, or the least.
    [[nodiscard]] kernel::Term extreme(bool negative) const {
        const bool single = format() == kernel::FloatFormat::Binary32;
        const std::uint64_t greatest = single ? std::uint64_t{0x7F7F'FFFFU} : std::uint64_t{0x7FEF'FFFF'FFFF'FFFFU};
        const std::uint64_t sign = std::uint64_t{1} << (single ? 31U : 63U);
        return literal(negative ? greatest | sign : greatest);
    }

  private:
    [[nodiscard]] kernel::FloatFormat format() const {
        return std::get<kernel::FloatType>(type_.node).format;
    }

    const kernel::Type& type_;
};

kernel::Proposition floating_magnitude(const kernel::Type& type, const kernel::Term& value,
                                       const kernel::Term& result) {
    const Values values(type);
    const kernel::Term zero = values.literal(0);
    const kernel::Term negated = kernel::Term::float_primitive(kernel::FloatOp::FNeg, type, {value});
    const auto where = [&](kernel::Proposition holds, const kernel::Term& magnitude) {
        return both(std::move(holds), both(values.same(result, magnitude), values.at_most(zero, result)));
    };
    return either(where(values.less(zero, value), value),
                  either(where(values.less(value, zero), negated),
                         either(where(values.equal(value, zero), zero),
                                both(values.classified(kernel::FloatOp::IsNan, value, true),
                                     values.classified(kernel::FloatOp::IsNan, result, true)))));
}

// The result is the first of the least of `count` values, or of the greatest:
// one case for each, in which it comes before every value after it and
// strictly before every value ahead of it.
std::optional<kernel::Proposition> first_of(const Values& values, std::size_t count, bool least) {
    const std::size_t binders = count + 1;
    const kernel::Term result = variable(binders, count);
    std::optional<kernel::Proposition> cases;
    for (std::size_t chosen = count; chosen-- > 0;) {
        const kernel::Term value = variable(binders, chosen);
        // No value compared is a NaN, so the result is at most itself.
        kernel::Proposition holds = both(values.same(result, value), values.at_most(result, result));
        for (std::size_t other = 0; other < count; ++other) {
            if (other == chosen) {
                continue;
            }
            const kernel::Term compared = variable(binders, other);
            const kernel::Term& low = least ? value : compared;
            const kernel::Term& high = least ? compared : value;
            holds = both(std::move(holds), other < chosen ? values.less(low, high) : values.at_most(low, high));
        }
        cases = cases ? either(std::move(holds), std::move(*cases)) : std::move(holds);
    }
    return cases;
}

} // namespace

bool is_numeric_summary(const source::LibraryCall& library, const LibrarySummary& summary) {
    switch (library.operation) {
        case Op::IsNan:
        case Op::IsInf:
        case Op::IsFinite:
        case Op::Magnitude:
            return true;
        case Op::Min:
        case Op::Max:
        case Op::Clamp:
            return summary.result.is_float();
        default:
            return false;
    }
}

std::optional<std::string> numeric_summary(LibrarySummary& summary) {
    const std::size_t count = summary.parameters.size();
    const auto all_floating = [&] {
        return count > 0 && summary.parameters.front().is_float() &&
               std::ranges::all_of(summary.parameters,
                                   [&](const kernel::Type& type) { return type == summary.parameters.front(); });
    };
    const K model = summary.library.container;
    const kernel::Term result = variable(count + 1, count);
    switch (summary.library.operation) {
        case Op::IsNan:
        case Op::IsInf: {
            const bool nan = summary.library.operation == Op::IsNan;
            if (model != (nan ? K::IsNan : K::IsInf) || count != 1 || !all_floating() ||
                !(summary.result == truth_type())) {
                return "a floating value is classified, and whether it is of the class is returned";
            }
            summary.postcondition = kernel::Proposition::equality(
                truth_type(), result,
                kernel::Term::float_primitive(nan ? kernel::FloatOp::IsNan : kernel::FloatOp::IsInf,
                                              summary.parameters.front(), {variable(2, 0)}));
            return std::nullopt;
        }
        case Op::IsFinite: {
            if (model != K::IsFinite || count != 1 || !all_floating() || !(summary.result == truth_type())) {
                return "a floating value is classified, and whether it is finite is returned";
            }
            const Values values(summary.parameters.front());
            const kernel::Term value = variable(2, 0);
            summary.postcondition =
                either(both(is(result, true), both(values.classified(kernel::FloatOp::IsFinite, value, true),
                                                   both(values.at_most(values.extreme(true), value),
                                                        values.at_most(value, values.extreme(false))))),
                       both(is(result, false), values.classified(kernel::FloatOp::IsFinite, value, false)));
            return std::nullopt;
        }
        case Op::Magnitude: {
            if (model != K::Magnitude || count != 1 || !(summary.result == summary.parameters.front())) {
                return "a number's magnitude is of its own type";
            }
            const kernel::Term value = variable(2, 0);
            if (summary.result.is_float()) {
                summary.postcondition = floating_magnitude(summary.result, value, result);
                return std::nullopt;
            }
            if (!summary.result.is_integer() || !kernel::is_machine(summary.result.integer_type()) ||
                summary.result.integer_type().signedness != kernel::Signedness::Signed) {
                return "a magnitude is taken of a signed integer or a floating value";
            }
            const kernel::IntType type = summary.result.integer_type();
            const kernel::Term zero = kernel::Term::literal(type, 0);
            const auto compared = [&](kernel::PrimOp op, const kernel::Term& lhs, const kernel::Term& rhs) {
                return kernel::predicate(kernel::Term::primitive(op, type, {lhs, rhs}), true);
            };
            // The least value has no counterpart its type holds.
            const kernel::Term least = kernel::Term::literal(type, -(kernel::Wide{1} << (type.width - 1U)));
            summary.preconditions.push_back(compared(kernel::PrimOp::Less, least, variable(1, 0)));
            const kernel::Proposition opposite = kernel::predicate(
                kernel::Term::primitive(
                    kernel::PrimOp::Equal, kernel::kMathInteger,
                    {kernel::Term::primitive(kernel::PrimOp::AddWrap, kernel::kMathInteger,
                                             {exact_counts::value(type, result), exact_counts::value(type, value)}),
                     kernel::Term::literal(kernel::kMathInteger, 0)}),
                true);
            summary.postcondition = either(
                both(compared(kernel::PrimOp::LessEqual, zero, value), compared(kernel::PrimOp::Equal, result, value)),
                both(compared(kernel::PrimOp::Less, value, zero),
                     both(opposite, compared(kernel::PrimOp::Less, zero, result))));
            return std::nullopt;
        }
        case Op::Min:
        case Op::Max: {
            const bool least = summary.library.operation == Op::Min;
            if (model != (least ? K::Min : K::Max) || !all_floating() ||
                !(summary.result == summary.parameters.front())) {
                return "values of one floating type are compared, and one of them is returned";
            }
            const Values values(summary.result);
            for (std::size_t next = count == 1 ? 0 : 1; next < count; ++next) {
                summary.preconditions.push_back(
                    values.ordered(variable(count, next == 0 ? 0 : next - 1), variable(count, next)));
            }
            summary.postcondition = first_of(values, count, least);
            if (!summary.postcondition)
                return "no value can be selected from an empty list";
            return std::nullopt;
        }
        case Op::Clamp: {
            if (model != K::Clamp || count != 3 || !all_floating() || !(summary.result == summary.parameters.front())) {
                return "a clamp takes a value and two bounds of one floating type, and returns that type";
            }
            const Values values(summary.result);
            summary.preconditions.push_back(values.at_most(variable(3, 1), variable(3, 2)));
            summary.preconditions.push_back(values.ordered(variable(3, 0), variable(3, 1)));
            const kernel::Term value = variable(4, 0);
            const kernel::Term low = variable(4, 1);
            const kernel::Term high = variable(4, 2);
            // None of the three is a NaN, so the result is at most itself.
            summary.postcondition =
                both(both(values.at_most(low, high), values.at_most(result, result)),
                     either(both(values.less(value, low), values.same(result, low)),
                            either(both(values.less(high, value), values.same(result, high)),
                                   both(both(values.at_most(low, value), values.at_most(value, high)),
                                        values.same(result, value)))));
            return std::nullopt;
        }
        default:
            return "it is no numeric function";
    }
}

} // namespace cppl::obligations::detail
