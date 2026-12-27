#include "bits.hpp"

#include "cppl/kernel/context.hpp"
#include "cppl/kernel/term.hpp"
#include "cppl/kernel/types.hpp"

#include <algorithm>
#include <cstddef>
#include <cstdint>
#include <functional>
#include <optional>
#include <string>
#include <type_traits>
#include <utility>
#include <variant>
#include <vector>

namespace cppl::obligations::detail {

namespace {

using kernel::PrimOp;
using kernel::Term;

Term literal(const kernel::IntType& type, kernel::Wide value) {
    return Term::literal(type, kernel::wrap_into(type, value));
}

Term apply(PrimOp op, const kernel::IntType& type, Term lhs, Term rhs) {
    return Term::primitive(op, type, {std::move(lhs), std::move(rhs)});
}

kernel::Wide power(std::uint16_t exponent) {
    return kernel::Wide{1} << exponent;
}

// A sum of many terms, nested as a balanced tree so that its depth grows with
// the logarithm of their number rather than with the number itself.
Term sum(const kernel::IntType& type, const std::vector<Term>& terms, std::size_t first, std::size_t last) {
    if (first == last) {
        return terms[first];
    }
    const std::size_t middle = first + ((last - first) / 2);
    return apply(PrimOp::AddWrap, type, sum(type, terms, first, middle), sum(type, terms, middle + 1, last));
}

Term sum(const kernel::IntType& type, const std::vector<Term>& terms) {
    if (terms.empty()) {
        return Term::literal(type, 0);
    }
    return sum(type, terms, 0, terms.size() - 1);
}

// The selection among `at(first)` to `at(last)` by the count's value, split in
// halves so that it nests as deep as the logarithm of the counts it covers. A
// count below `first` takes `at(first)`'s arm and one above `last` takes
// `at(last)`'s; the shift's obligation excludes both.
Term select_count(const kernel::IntType& result, const kernel::IntType& count_type, const Term& count,
                  std::uint16_t first, std::uint16_t last, const std::function<Term(std::uint16_t)>& at) {
    if (first == last) {
        return at(first);
    }
    const auto middle = static_cast<std::uint16_t>(first + ((last - first + 1) / 2));
    Term below = apply(PrimOp::Less, count_type, count, Term::literal(count_type, middle));
    return Term::primitive(PrimOp::Select, result,
                           {std::move(below), select_count(result, count_type, count, first, middle - 1, at),
                            select_count(result, count_type, count, middle, last, at)});
}

// The bits of `value` (a term of the unsigned type `bits`) at positions below
// `position`: its remainder by `2^position`. All `width` of them are the value
// itself, and none of them is zero.
Term low_bits(const kernel::IntType& bits, const Term& value, std::uint16_t position) {
    if (position == 0) {
        return Term::literal(bits, 0);
    }
    if (position >= bits.width) {
        return value;
    }
    return apply(PrimOp::Remainder, bits, value, Term::literal(bits, power(position)));
}

// `value & mask` for a constant mask: the sum, over each maximal run of set
// bits `lo..hi-1` of the mask, of the value's bits below `hi` less its bits
// below `lo`. Each difference is the value's bits within the run, so the sum
// is exactly the bits the mask keeps and never wraps.
Term masked(const kernel::IntType& bits, const Term& value, kernel::Wide mask) {
    std::vector<Term> runs;
    std::uint16_t position = 0;
    while (position < bits.width) {
        if (((mask >> position) & 1) == 0) {
            ++position;
            continue;
        }
        const std::uint16_t first = position;
        while (position < bits.width && ((mask >> position) & 1) != 0) {
            ++position;
        }
        Term upper = low_bits(bits, value, position);
        runs.push_back(first == 0 ? std::move(upper)
                                  : apply(PrimOp::SubWrap, bits, std::move(upper), low_bits(bits, value, first)));
    }
    return sum(bits, runs);
}

// Bit `position` of `value`, a term of the unsigned type `bits`: 0 or 1.
Term bit(const kernel::IntType& bits, const Term& value, std::uint16_t position) {
    Term shifted_down =
        position == 0 ? value : apply(PrimOp::Quotient, bits, value, Term::literal(bits, power(position)));
    if (position + 1 == bits.width) {
        return shifted_down;
    }
    return apply(PrimOp::Remainder, bits, std::move(shifted_down), Term::literal(bits, 2));
}

// `lhs & rhs` of two unknown values: the sum over every position of the
// product of the two bits there, weighted by the position's power of two.
Term conjoined(const kernel::IntType& bits, const Term& lhs, const Term& rhs) {
    std::vector<Term> weighted;
    weighted.reserve(bits.width);
    for (std::uint16_t position = 0; position < bits.width; ++position) {
        Term both = apply(PrimOp::MulWrap, bits, bit(bits, lhs, position), bit(bits, rhs, position));
        weighted.push_back(position == 0
                               ? std::move(both)
                               : apply(PrimOp::MulWrap, bits, Term::literal(bits, power(position)), std::move(both)));
    }
    return sum(bits, weighted);
}

// `|` and `^` from `&`: over values of `w` bits, `a | b = a + b - (a & b)` and
// `a ^ b = a + b - 2 (a & b)`, each result again of `w` bits, so the modular
// sums state them exactly.
Term combined(BitOperation operation, const kernel::IntType& bits, const Term& lhs, const Term& rhs, Term both) {
    if (operation == BitOperation::And) {
        return both;
    }
    Term total = apply(PrimOp::AddWrap, bits, lhs, rhs);
    if (operation == BitOperation::Or) {
        return apply(PrimOp::SubWrap, bits, std::move(total), std::move(both));
    }
    return apply(PrimOp::SubWrap, bits, std::move(total),
                 apply(PrimOp::MulWrap, bits, literal(bits, 2), std::move(both)));
}

const kernel::Prim* binary_of(const Term& term, PrimOp op, const kernel::IntType& bits) {
    const auto* node = std::get_if<kernel::Prim>(&term.node);
    return node && node->op == op && node->type == bits && node->arguments.size() == 2 ? node : nullptr;
}

// An unsigned remainder by a power of two lies entirely below that
// boundary. Subtracting the same low part from a value (possibly already
// reduced by a multiple of that power) clears all bits below it.
bool disjoint_runs(const kernel::IntType& bits, const Term& low, const Term& high) {
    const auto* remainder = binary_of(low, PrimOp::Remainder, bits);
    const auto* difference = binary_of(high, PrimOp::SubWrap, bits);
    if (!remainder || !difference)
        return false;
    const auto* divisor = std::get_if<kernel::Literal>(&remainder->arguments[1].node);
    const auto* removed = binary_of(difference->arguments[1], PrimOp::Remainder, bits);
    if (!divisor || divisor->type != bits || divisor->value <= 0 || (divisor->value & (divisor->value - 1)) != 0 ||
        !removed || removed->arguments[1] != remainder->arguments[1])
        return false;
    const Term& upper = difference->arguments[0];
    if (upper == removed->arguments[0])
        return true;
    const auto* reduced = binary_of(upper, PrimOp::Remainder, bits);
    if (!reduced || reduced->arguments[0] != removed->arguments[0])
        return false;
    const auto* limit = std::get_if<kernel::Literal>(&reduced->arguments[1].node);
    return limit && limit->type == bits && limit->value > 0 && limit->value % divisor->value == 0;
}

// Each of the width positions in conjoined restates both operands and
// at most 13 other nodes. Combined repeats them once. Masked uses at
// most two occurrences in each of at most (width + 1) / 2 runs.
std::uint64_t expansion(const kernel::IntType& type, const Term& lhs, const Term& rhs) {
    constexpr std::uint64_t cap = kMaxBitTermNodes + 1;
    return (std::uint64_t{type.width} + 2) * (term_nodes(lhs, cap) + term_nodes(rhs, cap) + 18);
}

// Recognize the complete core expression of a previous unsigned XOR.
// The sum alone says nothing about the subtracted intersection. Rebuild
// and compare the entire tree, within the outer operation's node budget.
const Term* cancelled(const kernel::IntType& bits, const Term& pair, const Term& other, std::uint64_t& work) {
    const auto* outer = binary_of(pair, PrimOp::SubWrap, bits);
    const auto* sum = outer ? binary_of(outer->arguments[0], PrimOp::AddWrap, bits) : nullptr;
    if (!sum)
        return nullptr;
    const auto& a = sum->arguments[0];
    const auto& b = sum->arguments[1];
    const auto* survivor = a == other ? &b : b == other ? &a : nullptr;
    if (!survivor)
        return nullptr;
    // Charge the full inner expansion before rebuilding it, even for
    // near misses.
    work += expansion(bits, a, b);
    if (work > kMaxBitTermNodes || pair != combined(BitOperation::Xor, bits, a, b, conjoined(bits, a, b)))
        return nullptr;
    return survivor;
}

const Term* cancellation(const kernel::IntType& type, const Term& lhs, const Term& rhs, std::uint64_t& work) {
    if (type.signedness != kernel::Signedness::Unsigned)
        return nullptr;
    if (const auto* remaining = cancelled(type, lhs, rhs, work))
        return remaining;
    return cancelled(type, rhs, lhs, work);
}

// The nodes of `term`, counted no further than `cap`, so that measuring an
// operand already past the bound costs no more than the bound. The walk keeps
// its own stack, since a term may nest deeper than the call stack should go.
std::uint64_t nodes(const Term& term, std::uint64_t cap) {
    static_assert(std::variant_size_v<decltype(Term::node)> == 8,
                  "a kernel term former was added or removed: decide here which of its parts are terms");
    std::uint64_t counted = 0;
    std::vector<const Term*> pending{&term};
    while (!pending.empty() && counted < cap) {
        const Term* next = pending.back();
        pending.pop_back();
        ++counted;
        const std::vector<Term>* parts = std::visit(
            [](const auto& node) -> const std::vector<Term>* {
                using Node = std::decay_t<decltype(node)>;
                if constexpr (std::is_same_v<Node, kernel::Var> || std::is_same_v<Node, kernel::Literal> ||
                              std::is_same_v<Node, kernel::FloatLiteral>) {
                    return nullptr;
                } else {
                    return &node.arguments;
                }
            },
            next->node);
        if (parts != nullptr) {
            for (const Term& part : *parts) {
                pending.push_back(&part);
            }
        }
    }
    return std::min(counted, cap);
}

kernel::Wide fold(BitOperation operation, kernel::Wide lhs, kernel::Wide rhs) {
    const auto a = static_cast<kernel::WideUnsigned>(lhs);
    const auto b = static_cast<kernel::WideUnsigned>(rhs);
    switch (operation) {
        case BitOperation::And:
            return static_cast<kernel::Wide>(a & b);
        case BitOperation::Or:
            return static_cast<kernel::Wide>(a | b);
        case BitOperation::Xor:
            return static_cast<kernel::Wide>(a ^ b);
    }
    return 0;
}

} // namespace

Term unsigned_bit(const kernel::IntType& bits, const Term& value, std::uint16_t position) {
    return bit(bits, value, position);
}

std::optional<kernel::Wide> constant_value(const Term& term) {
    const kernel::Context none;
    const auto normal = kernel::normalize(none, term);
    if (!normal) {
        return std::nullopt;
    }
    if (const auto* folded = std::get_if<kernel::Literal>(&normal->node)) {
        return folded->value;
    }
    return std::nullopt;
}

Term by_count(const kernel::IntType& result, const kernel::IntType& count_type, const Term& count, std::uint16_t width,
              const std::function<Term(std::uint16_t)>& at) {
    const auto last = static_cast<std::uint16_t>(width - 1);
    if (const auto constant = constant_value(count)) {
        return *constant >= 0 && *constant < width ? at(static_cast<std::uint16_t>(*constant)) : at(last);
    }
    // A count type too narrow to hold every count is covered as far as it
    // reaches; a count it cannot hold never occurs.
    const auto reach = static_cast<std::uint16_t>(
        std::min<kernel::Wide>(last, std::max<kernel::Wide>(0, kernel::maximum_value(count_type))));
    return select_count(result, count_type, count, 0, reach, at);
}

Term shifted(bool left, bool every_operand, const kernel::IntType& type, const Term& value,
             const kernel::IntType& count_type, const Term& count) {
    if (left || !every_operand || type.signedness != kernel::Signedness::Signed) {
        Term scale = by_count(type, count_type, count, type.width,
                              [&](std::uint16_t position) { return literal(type, power(position)); });
        return apply(left ? PrimOp::MulWrap : PrimOp::Quotient, type, value, std::move(scale));
    }
    // `x >> k` rounded down: the truncated quotient where `x` is nonnegative,
    // and `(x + 1) / 2^k - 1` where it is negative, since truncation rounds
    // that one up. By `w - 1`, whose power the type cannot hold, every
    // negative value gives -1 and every other 0.
    const auto last = static_cast<std::uint16_t>(type.width - 1);
    Term negative = apply(PrimOp::Less, type, value, Term::literal(type, 0));
    Term sign = Term::primitive(PrimOp::Select, type, {negative, literal(type, -1), Term::literal(type, 0)});
    const std::optional<kernel::Wide> constant = constant_value(count);
    if (constant && *constant >= last) {
        return sign;
    }
    Term below =
        by_count(type, count_type, count, last, [&](std::uint16_t position) { return literal(type, power(position)); });
    Term rounded =
        apply(PrimOp::SubWrap, type,
              apply(PrimOp::Quotient, type, apply(PrimOp::AddWrap, type, value, Term::literal(type, 1)), below),
              Term::literal(type, 1));
    Term general = Term::primitive(
        PrimOp::Select, type, {std::move(negative), std::move(rounded), apply(PrimOp::Quotient, type, value, below)});
    if (constant || kernel::maximum_value(count_type) < last) {
        return general;
    }
    return Term::primitive(
        PrimOp::Select, type,
        {apply(PrimOp::Less, count_type, count, Term::literal(count_type, last)), std::move(general), std::move(sign)});
}

Term bitwise(BitOperation operation, const kernel::IntType& type, const Term& lhs, const Term& rhs) {
    const kernel::IntType bits{type.width, kernel::Signedness::Unsigned};
    const bool reinterpreted = type.signedness == kernel::Signedness::Signed;
    if (operation == BitOperation::Xor) {
        if (lhs == rhs)
            return literal(type, 0);
        std::uint64_t work = 0;
        if (const auto* remaining = cancellation(type, lhs, rhs, work))
            return *remaining;
    }
    if (!reinterpreted && operation == BitOperation::Or &&
        (disjoint_runs(bits, lhs, rhs) || disjoint_runs(bits, rhs, lhs)))
        return apply(PrimOp::AddWrap, bits, lhs, rhs);
    const auto as_bits = [&](const Term& operand) {
        return reinterpreted ? Term::primitive(PrimOp::Convert, bits, {operand}) : operand;
    };
    const Term left = as_bits(lhs);
    const Term right = as_bits(rhs);
    const std::optional<kernel::Wide> left_constant = constant_value(left);
    const std::optional<kernel::Wide> right_constant = constant_value(right);

    Term result;
    if (left_constant && right_constant) {
        result = literal(bits, fold(operation, *left_constant, *right_constant));
    } else if (left_constant || right_constant) {
        const kernel::Wide mask = left_constant ? *left_constant : *right_constant;
        const Term& value = left_constant ? right : left;
        // `x ^ ~0` is `~x`, which over `w` bits is the greatest value less `x`.
        if (operation == BitOperation::Xor && mask == kernel::maximum_value(bits)) {
            result = apply(PrimOp::SubWrap, bits, Term::literal(bits, mask), value);
        } else {
            result = combined(operation, bits, value, Term::literal(bits, mask), masked(bits, value, mask));
        }
    } else {
        result = combined(operation, bits, left, right, conjoined(bits, left, right));
    }
    // The bits read back as the signed type: two's-complement reduction, which
    // is how C++ represents a signed value, never a C++ conversion of a value.
    return reinterpreted ? Term::primitive(PrimOp::Convert, type, {std::move(result)}) : result;
}

std::uint64_t bitwise_nodes(BitOperation operation, const kernel::IntType& type, const Term& lhs, const Term& rhs) {
    constexpr std::uint64_t cap = kMaxBitTermNodes + 1;
    std::uint64_t work = 0;
    if (operation == BitOperation::Xor) {
        if (lhs == rhs)
            return 1;
        if (const auto* remaining = cancellation(type, lhs, rhs, work))
            return work + nodes(*remaining, cap);
    }
    return work + expansion(type, lhs, rhs);
}

std::uint64_t shift_nodes(bool left, bool every_operand, const kernel::IntType& type, const Term& value,
                          const Term& count) {
    // A shift by an unknown count selects among at most `width` counts, with
    // the count and three nodes at each selection; C++20's signed right shift
    // restates the value four times and the selection twice. A left shift's
    // overflow bound is one such selection beside the value.
    constexpr std::uint64_t cap = kMaxBitTermNodes + 1;
    const bool floored = !left && every_operand && type.signedness == kernel::Signedness::Signed;
    const std::uint64_t value_copies = floored ? 4 : 1;
    const std::uint64_t selections = floored ? 2 : 1;
    return (value_copies * (nodes(value, cap) + 4)) +
           (selections * (std::uint64_t{type.width} + 1) * (nodes(count, cap) + 4)) + 32;
}

std::uint64_t term_nodes(const Term& term, std::uint64_t cap) {
    return nodes(term, cap);
}

std::optional<std::string> oversized_bit_term(std::uint64_t stated, bool shift) {
    if (stated <= kMaxBitTermNodes) {
        return std::nullopt;
    }
    return std::string(shift ? "the core states a shift by an unknown count as a selection among every count, "
                               "restating the count once for each"
                             : "the core states '&', '|' and '^' over every bit of their operands, restating each "
                               "operand up to once per bit") +
           ", so the shift and bitwise operations of this value could state more than " +
           std::to_string(kMaxBitTermNodes) +
           " nodes, and this one is refused rather than built; a local does not shorten them, since its value is "
           "substituted where it is read";
}

kernel::Wide greatest_shifted(const kernel::IntType& type, std::uint16_t count) {
    return kernel::maximum_value(type) >> count;
}

} // namespace cppl::obligations::detail
