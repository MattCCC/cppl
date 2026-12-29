#pragma once

// Independent structural lowering of integer bit operations for the M5
// coverage pass. The production bits.cpp is not called. These constructors
// are used only after the caller has reserved a conservative expansion budget.
#include "cppl/kernel/context.hpp"
#include "cppl/kernel/term.hpp"
#include "cppl/kernel/types.hpp"
#include "cppl/vir/expr.hpp"

#include <algorithm>
#include <cstddef>
#include <cstdint>
#include <optional>
#include <utility>
#include <variant>
#include <vector>

namespace cppl::obligations::detail::coverage_bits {

using Int = kernel::IntType;
using Term = kernel::Term;
using Op = kernel::PrimOp;
using Binary = vir::BinaryOp;
using Wide = kernel::Wide;

inline Term literal(Int t, Wide n) {
    return Term::literal(t, kernel::wrap_into(t, n));
}
inline Term binary(Op op, Int t, Term a, Term b) {
    return Term::primitive(op, t, {std::move(a), std::move(b)});
}
inline Term select(Int t, Term p, Term a, Term b) {
    return Term::primitive(Op::Select, t, {std::move(p), std::move(a), std::move(b)});
}
inline Wide power(std::uint16_t p) {
    return Wide{1} << p;
}
inline std::optional<Wide> constant(const Term& t) {
    const kernel::Context context;
    auto normal = kernel::normalize(context, t);
    if (!normal)
        return std::nullopt;
    if (const auto* n = std::get_if<kernel::Literal>(&normal->node))
        return n->value;
    return std::nullopt;
}
inline Term balanced_sum(Int t, const std::vector<Term>& xs, std::size_t first, std::size_t count) {
    if (!count)
        return Term::literal(t, 0);
    if (count == 1)
        return xs[first];
    const auto left = (count + 1) / 2;
    return binary(Op::AddWrap, t, balanced_sum(t, xs, first, left), balanced_sum(t, xs, first + left, count - left));
}
inline Term low(Int t, const Term& x, std::uint16_t n) {
    if (!n)
        return Term::literal(t, 0);
    if (n >= t.width)
        return x;
    return binary(Op::Remainder, t, x, Term::literal(t, power(n)));
}
inline Term bit(Int t, const Term& x, std::uint16_t n) {
    auto down = n ? binary(Op::Quotient, t, x, Term::literal(t, power(n))) : x;
    return n + 1 == t.width ? std::move(down) : binary(Op::Remainder, t, std::move(down), Term::literal(t, 2));
}
inline Term and_mask(Int t, const Term& x, Wide mask) {
    std::vector<Term> pieces;
    // Scan runs using unsigned bit tests. Each emitted piece is one maximal
    // contiguous run, and the balanced grouping is the core's canonical one.
    const auto set = [&](std::uint16_t n) {
        return (static_cast<kernel::WideUnsigned>(mask) & (kernel::WideUnsigned{1} << n)) != 0;
    };
    for (std::uint16_t i = 0; i < t.width;) {
        if (!set(i)) {
            ++i;
            continue;
        }
        const auto start = i;
        do {
            ++i;
        } while (i < t.width && set(i));
        auto high = low(t, x, i);
        pieces.push_back(start ? binary(Op::SubWrap, t, std::move(high), low(t, x, start)) : std::move(high));
    }
    return balanced_sum(t, pieces, 0, pieces.size());
}
inline Term and_terms(Int t, const Term& a, const Term& b) {
    std::vector<Term> pieces;
    pieces.reserve(t.width);
    for (std::uint16_t i = 0; i < t.width; ++i) {
        auto both = binary(Op::MulWrap, t, bit(t, a, i), bit(t, b, i));
        if (i) {
            both = binary(Op::MulWrap, t, Term::literal(t, power(i)), std::move(both));
        }
        pieces.push_back(std::move(both));
    }
    return balanced_sum(t, pieces, 0, pieces.size());
}
inline Term finish_bits(Binary op, Int t, const Term& a, const Term& b, Term both) {
    if (op == Binary::BitAnd)
        return both;
    if (op == Binary::BitXor)
        both = binary(Op::MulWrap, t, literal(t, 2), std::move(both));
    return binary(Op::SubWrap, t, binary(Op::AddWrap, t, a, b), std::move(both));
}
// Independently recover the two digit ranges from their respective
// remainder and difference terms. Only a power-of-two split separates
// bits, and both endpoints of the difference must use the same value.
inline const std::vector<Term>* operands_of(const Term& x, Int t, Op op) {
    const auto* p = std::get_if<kernel::Prim>(&x.node);
    if (!p || p->type != t || p->op != op || p->arguments.size() != 2)
        return nullptr;
    return &p->arguments;
}
inline bool separated(Int t, const Term& upper, const Term& lower) {
    const auto* run = operands_of(upper, t, Op::SubWrap);
    if (!run)
        return false;
    const auto* base = operands_of(run->back(), t, Op::Remainder);
    const auto* low = operands_of(lower, t, Op::Remainder);
    if (!base || !low || low->back() != base->back())
        return false;
    const auto* bound = std::get_if<kernel::Literal>(&base->back().node);
    if (!bound || bound->type != t || bound->value <= 0)
        return false;
    Wide divisor = bound->value;
    while (divisor % 2 == 0)
        divisor /= 2;
    if (divisor != 1)
        return false;
    if (base->front() == run->front())
        return true;
    const auto* reduced = operands_of(run->front(), t, Op::Remainder);
    if (!reduced || reduced->front() != base->front())
        return false;
    const auto* top = std::get_if<kernel::Literal>(&reduced->back().node);
    return top && top->type == t && top->value > 0 && top->value % bound->value == 0;
}
inline std::optional<Term> undo_xor(Int t, const Term& value, const Term& key) {
    const auto* difference = operands_of(value, t, Op::SubWrap);
    if (!difference)
        return std::nullopt;
    const auto* sum = operands_of(difference->front(), t, Op::AddWrap);
    if (!sum || (sum->front() != key && sum->back() != key))
        return std::nullopt;
    const auto* factor = operands_of(difference->back(), t, Op::MulWrap);
    if (!factor || factor->front() != literal(t, 2) || factor->back() != and_terms(t, sum->front(), sum->back()))
        return std::nullopt;
    return sum->front() == key ? sum->back() : sum->front();
}
inline Term bitwise(Binary op, Int t, const Term& a, const Term& b) {
    const Int u{t.width, kernel::Signedness::Unsigned};
    const bool sign = t.signedness == kernel::Signedness::Signed;
    if (op == Binary::BitXor && a == b)
        return literal(t, 0);
    if (op == Binary::BitXor && !sign) {
        if (auto result = undo_xor(t, a, b))
            return *result;
        if (auto result = undo_xor(t, b, a))
            return *result;
    }
    if (op == Binary::BitOr && !sign && (separated(t, a, b) || separated(t, b, a)))
        return binary(Op::AddWrap, t, a, b);
    const auto convert = [&](const Term& x) {
        return sign ? Term::primitive(Op::Convert, u, {x}) : x;
    };
    const auto x = convert(a), y = convert(b);
    const auto xc = constant(x), yc = constant(y);
    auto result = [&]() -> Term {
        if (xc && yc) {
            const auto v = static_cast<kernel::WideUnsigned>(*xc), w = static_cast<kernel::WideUnsigned>(*yc);
            return literal(u, static_cast<Wide>(op == Binary::BitAnd ? v & w : op == Binary::BitOr ? v | w : v ^ w));
        }
        if (xc || yc) {
            const auto mask = xc ? *xc : *yc;
            const auto& value = xc ? y : x;
            if (op == Binary::BitXor && mask == kernel::maximum_value(u))
                return binary(Op::SubWrap, u, Term::literal(u, mask), value);
            return finish_bits(op, u, value, Term::literal(u, mask), and_mask(u, value, mask));
        }
        return finish_bits(op, u, x, y, and_terms(u, x, y));
    }();
    return sign ? Term::primitive(Op::Convert, t, {std::move(result)}) : std::move(result);
}

// A balanced decision tree over all representable counts. Outside the
// selected interval it saturates to an endpoint; the separately generated
// definedness obligations exclude the out-of-range counts.
template <class At>
Term count_tree(Int result, Int count_type, const Term& count, std::uint16_t lo, std::uint16_t hi, const At& at) {
    if (lo == hi)
        return at(lo);
    const auto mid = static_cast<std::uint16_t>(lo + (hi - lo + 1) / 2);
    return select(result, binary(Op::Less, count_type, count, Term::literal(count_type, mid)),
                  count_tree(result, count_type, count, lo, static_cast<std::uint16_t>(mid - 1), at),
                  count_tree(result, count_type, count, mid, hi, at));
}
template <class At> Term by_count(Int result, Int count_type, const Term& count, std::uint16_t width, const At& at) {
    const auto last = static_cast<std::uint16_t>(width - 1);
    if (auto c = constant(count))
        return at(*c >= 0 && *c < width ? static_cast<std::uint16_t>(*c) : last);
    const auto hi =
        static_cast<std::uint16_t>(std::min<Wide>(last, std::max<Wide>(0, kernel::maximum_value(count_type))));
    return count_tree(result, count_type, count, 0, hi, at);
}
inline Term shift(bool left, bool every, Int t, const Term& x, Int ct, const Term& count) {
    const auto scale_at = [&](std::uint16_t n) {
        return literal(t, power(n));
    };
    if (left || !every || t.signedness != kernel::Signedness::Signed)
        return binary(left ? Op::MulWrap : Op::Quotient, t, x, by_count(t, ct, count, t.width, scale_at));
    const auto last = static_cast<std::uint16_t>(t.width - 1);
    auto negative = binary(Op::Less, t, x, Term::literal(t, 0));
    auto sign = select(t, negative, literal(t, -1), Term::literal(t, 0));
    const auto c = constant(count);
    if (c && *c >= last)
        return sign;
    const auto scale = by_count(t, ct, count, last, scale_at);
    auto rounded =
        binary(Op::SubWrap, t, binary(Op::Quotient, t, binary(Op::AddWrap, t, x, Term::literal(t, 1)), scale),
               Term::literal(t, 1));
    auto general = select(t, std::move(negative), std::move(rounded), binary(Op::Quotient, t, x, scale));
    if (c || kernel::maximum_value(ct) < last)
        return general;
    return select(t, binary(Op::Less, ct, count, Term::literal(ct, last)), std::move(general), std::move(sign));
}

} // namespace cppl::obligations::detail::coverage_bits
