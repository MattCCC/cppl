#include "bits.hpp"
#include "cppl/kernel/term.hpp"
#include "cppl/kernel/types.hpp"
#include "cppl/source/representation.hpp"
#include "exact_counts.hpp"
#include "library.hpp"

#include <algorithm>
#include <bit>
#include <cstddef>
#include <cstdint>
#include <optional>
#include <utility>
#include <variant>
#include <vector>

// SPEC: STDOBL-043. No new proof rule: each library result is defined using
// existing total primitives over the resolved argument domains.
namespace cppl::obligations::detail {
namespace {

using K = source::RepresentationKind;
using kernel::FloatOp;
using kernel::PrimOp;
using kernel::Term;
using kernel::Type;

Term boolean(bool value) {
    return Term::literal(kernel::kBoolean, value ? 1 : 0);
}

Term choose(Term condition, Term yes, Term no) {
    return Term::primitive(PrimOp::Select, kernel::kBoolean, {std::move(condition), std::move(yes), std::move(no)});
}

bool native_integer(const Type& type) {
    return type.is_integer() && !kernel::is_unbounded(type.integer_type()) && type.integer_type() != kernel::kBoolean;
}

// [bit.rotate]. For a power-of-two width W, converting the signed count
// to W unsigned bits preserves its residue modulo W, even for INT_MIN.
// The two pieces occupy disjoint bit positions. The zero arm needs no
// divisor 2^W (which the operand type cannot represent).
std::optional<Term> rotation(K model, const std::vector<Type>& types, const std::vector<Term>& args,
                             const Type& result) {
    if (types.size() != 2 || !native_integer(types[0]) || !native_integer(types[1]) || types[0] != result ||
        types[1].integer_type().signedness != kernel::Signedness::Signed)
        return std::nullopt;
    const auto bits = result.integer_type();
    const auto width = bits.width;
    if (bits.signedness != kernel::Signedness::Unsigned || width < 8 || width > 64 || !std::has_single_bit(width) ||
        (2 * term_nodes(args[0], kMaxBitTermNodes) + term_nodes(args[1], kMaxBitTermNodes) + 12) * width >
            kMaxBitTermNodes)
        return std::nullopt;
    const auto amount = Term::primitive(PrimOp::Convert, bits, {args[1]});
    const auto residue = Term::primitive(PrimOp::Remainder, bits, {amount, Term::literal(bits, width)});
    return by_count(bits, bits, residue, width, [&](std::uint16_t position) {
        if (position == 0)
            return args[0];
        const auto left = model == K::RotateLeft ? position : width - position;
        const auto high =
            Term::primitive(PrimOp::MulWrap, bits, {args[0], Term::literal(bits, kernel::Wide{1} << left)});
        const auto low =
            Term::primitive(PrimOp::Quotient, bits, {args[0], Term::literal(bits, kernel::Wide{1} << (width - left))});
        return Term::primitive(PrimOp::AddWrap, bits, {high, low});
    });
}

// [bit.byteswap]. The supported targets have eight-bit bytes and no
// padding in standard integers. Read and reassemble the unsigned bits.
std::optional<Term> reversed_bytes(const Type& input, const Term& value, const Type& result) {
    if (!native_integer(input) || input != result)
        return std::nullopt;
    const auto type = input.integer_type();
    if (type.width < 8 || type.width > 64 || type.width % 8 != 0 ||
        (term_nodes(value, kMaxBitTermNodes) + 10) * (type.width / 8) > kMaxBitTermNodes)
        return std::nullopt;
    if (type.width == 8)
        return value;
    const kernel::IntType bits{type.width, kernel::Signedness::Unsigned};
    const auto word = bits == type ? value : Term::primitive(PrimOp::Convert, bits, {value});
    const auto base = Term::literal(bits, 256);
    auto answer = Term::literal(bits, 0);
    for (unsigned shift = 0; shift < type.width; shift += 8) {
        auto part = Term::primitive(PrimOp::Quotient, bits, {word, Term::literal(bits, kernel::Wide{1} << shift)});
        auto byte = Term::primitive(PrimOp::Remainder, bits, {std::move(part), base});
        auto prefix = Term::primitive(PrimOp::MulWrap, bits, {std::move(answer), base});
        answer = Term::primitive(PrimOp::AddWrap, bits, {std::move(prefix), std::move(byte)});
    }
    return bits == type ? answer : Term::primitive(PrimOp::Convert, type, {std::move(answer)});
}

// [bit.count], [bit.pow.two]. Each input digit is extracted at the native
// unsigned width. A run stops at the first differing bit from the named end.
std::optional<Term> bit_query(K model, const Type& input, const Term& value, const Type& result) {
    if (!native_integer(input) || input.integer_type().width > 64 ||
        input.integer_type().signedness != kernel::Signedness::Unsigned || !result.is_integer() ||
        kernel::is_unbounded(result.integer_type()))
        return std::nullopt;
    const auto bits = input.integer_type();
    const auto out = result.integer_type();
    if (model == K::BitCeil) {
        if (bits != out || bits.width < 8 || (term_nodes(value, kMaxBitTermNodes) + 4) * bits.width > kMaxBitTermNodes)
            return std::nullopt;
        // The summary requires x <= 2^(W-1). Select the least power
        // greater than or equal to x, including 1 for both 0 and 1.
        auto answer = Term::literal(bits, kernel::Wide{1} << (bits.width - 1));
        for (int i = bits.width - 2; i >= 0; --i) {
            const auto power = Term::literal(bits, kernel::Wide{1} << i);
            auto fits = Term::primitive(PrimOp::LessEqual, bits, {value, power});
            answer = Term::primitive(PrimOp::Select, bits, {std::move(fits), power, std::move(answer)});
        }
        return answer;
    }
    const bool single = model == K::HasSingleBit;
    const bool floor = model == K::BitFloor;
    const bool trailing = model == K::CountrZero || model == K::CountrOne;
    const bool ones = model == K::CountlOne || model == K::CountrOne;
    if ((single && out != kernel::kBoolean) || (floor && out != bits) ||
        (!single && !floor && !kernel::is_representable(out, bits.width)) ||
        (term_nodes(value, kMaxBitTermNodes) + 10) * bits.width > kMaxBitTermNodes)
        return std::nullopt;
    const bool run = trailing || model == K::CountlZero || model == K::CountlOne;
    Term answer = Term::literal(out, run ? bits.width : 0);
    for (std::uint16_t i = 0; i < bits.width; ++i) {
        const auto pos = trailing ? static_cast<std::uint16_t>(bits.width - 1 - i) : i;
        const auto scale = kernel::Wide{1} << pos;
        if (single) {
            const Term exactly = Term::primitive(PrimOp::Equal, bits, {value, Term::literal(bits, scale)});
            answer = choose(exactly, boolean(true), std::move(answer));
            continue;
        }
        const Term digit = unsigned_bit(bits, value, pos);
        if (model == K::Popcount) {
            answer = Term::primitive(PrimOp::AddWrap, out,
                                     {std::move(answer), Term::primitive(PrimOp::Convert, out, {digit})});
            continue;
        }
        const Term stop = Term::primitive(PrimOp::Equal, bits, {digit, Term::literal(bits, ones ? 0 : 1)});
        const kernel::Wide found = run ? bits.width - 1 - i : (floor ? scale : i + 1);
        answer = Term::primitive(PrimOp::Select, out, {stop, Term::literal(out, found), std::move(answer)});
    }
    return answer;
}

std::optional<Term> integer_test(K model, const std::vector<Type>& types, const std::vector<Term>& args) {
    if (!native_integer(types[0]) || !native_integer(types[1]))
        return std::nullopt;
    // [utility.intcmp] compares mathematical values. In particular -1 is
    // less than every unsigned value, even one of the same width.
    Term x = exact_counts::value(types[0].integer_type(), args[0]);
    const auto target = types[1].integer_type();
    if (model == K::InRange) {
        const auto lo = Term::literal(kernel::kMathInteger, kernel::minimum_value(target));
        const auto hi = Term::literal(kernel::kMathInteger, kernel::maximum_value(target));
        return choose(Term::primitive(PrimOp::LessEqual, kernel::kMathInteger, {lo, x}),
                      Term::primitive(PrimOp::LessEqual, kernel::kMathInteger, {x, hi}), boolean(false));
    }
    const auto compare = [&](PrimOp op) {
        return Term::primitive(op, kernel::kMathInteger, {x, exact_counts::value(target, args[1])});
    };
    switch (model) {
        case K::CmpEqual:
            return compare(PrimOp::Equal);
        case K::CmpNotEqual:
            return compare(PrimOp::NotEqual);
        case K::CmpLess:
            return compare(PrimOp::Less);
        case K::CmpLessEqual:
            return compare(PrimOp::LessEqual);
        case K::CmpGreater:
            return compare(PrimOp::Greater);
        case K::CmpGreaterEqual:
            return compare(PrimOp::GreaterEqual);
        default:
            return std::nullopt;
    }
}

std::optional<Term> floating_test(K model, const std::vector<Type>& types, const std::vector<Term>& args) {
    if (!types[0].is_float() || types[0] != types[1])
        return std::nullopt;
    const auto compare = [&](FloatOp op, bool reverse = false) {
        return Term::float_primitive(op, types[0], {args[reverse ? 1 : 0], args[reverse ? 0 : 1]});
    };
    switch (model) {
        case K::IsLess:
            return compare(FloatOp::FLt);
        case K::IsGreater:
            return compare(FloatOp::FLt, true);
        case K::IsLessEqual:
            return compare(FloatOp::FLe);
        case K::IsGreaterEqual:
            return compare(FloatOp::FLe, true);
        case K::IsUnordered:
            return compare(FloatOp::FUnord);
        case K::IsLessGreater:
            // Unlike !=, both directions are false for an unordered pair.
            return choose(compare(FloatOp::FLt), boolean(true), compare(FloatOp::FLt, true));
        default:
            return std::nullopt;
    }
}

bool scalar_array(const Type& type, std::optional<Type>& element, std::uint32_t& extent) {
    const auto* array = std::get_if<kernel::ValueType>(&type.node);
    if (!array || array->projections.size() > source::kMaxAlgorithmExtent)
        return false;
    for (const Type& item : array->projections) {
        if ((!item.is_integer() && !item.is_float()) || (element && *element != item))
            return false;
        element = item;
    }
    extent = static_cast<std::uint32_t>(array->projections.size());
    return true;
}

std::optional<Term> algorithm(K model, const std::vector<Type>& types, const std::vector<Term>& args,
                              const Type& result) {
    std::uint32_t left = 0;
    std::uint32_t right = 0;
    std::optional<Type> element;
    if (types.size() != (model == K::IsSorted ? 1U : 2U) || !scalar_array(types[0], element, left))
        return std::nullopt;
    // A needle in a clause can itself be a large bit expression. Limit
    // substitution into the per-element fold before constructing any copy.
    if ((model == K::Count || model == K::RangesContains) &&
        (term_nodes(args[1], kMaxBitTermNodes) + 10) * left > kMaxBitTermNodes)
        return std::nullopt;
    const auto item = [&](std::size_t which, std::uint32_t index) {
        return Term::project(types[which], index, args[which]);
    };
    const auto equal = [&](Term x, Term y) {
        if (element->is_float())
            return Term::float_primitive(FloatOp::FEq, *element, {std::move(x), std::move(y)});
        return Term::primitive(PrimOp::Equal, element->integer_type(), {std::move(x), std::move(y)});
    };
    if (model == K::Count || model == K::RangesContains) {
        if ((!types[1].is_integer() && !types[1].is_float()) || (element && *element != types[1]))
            return std::nullopt;
        if (model == K::RangesContains) {
            Term found = boolean(false);
            for (std::uint32_t i = 0; i < left; ++i)
                found = choose(equal(item(0, i), args[1]), boolean(true), std::move(found));
            return found;
        }
        if (!native_integer(result) || !kernel::is_representable(result.integer_type(), left))
            return std::nullopt;
        const auto width = result.integer_type();
        const Term zero = Term::literal(width, 0);
        const Term one = Term::literal(width, 1);
        Term count = zero;
        // Every partial sum is between zero and the representable extent.
        for (std::uint32_t i = 0; i < left; ++i) {
            Term add = Term::primitive(PrimOp::Select, width, {equal(item(0, i), args[1]), one, zero});
            count = Term::primitive(PrimOp::AddWrap, width, {std::move(count), std::move(add)});
        }
        return count;
    }
    if (model != K::IsSorted && !scalar_array(types[1], element, right))
        return std::nullopt;
    if (model == K::Equal || model == K::PrefixEqual || model == K::RangesStartsWith || model == K::RangesEndsWith) {
        // The three-iterator overload *requires* enough elements. By
        // contrast starts_with and ends_with answer false for a longer key.
        if (model == K::PrefixEqual && left > right)
            return std::nullopt;
        const bool subrange = model == K::RangesStartsWith || model == K::RangesEndsWith;
        if ((model == K::Equal && left != right) || (subrange && right > left))
            return boolean(false);
        const auto offset = model == K::RangesEndsWith ? left - right : 0U;
        Term same = boolean(true);
        for (std::uint32_t i = subrange ? right : left; i > 0; --i)
            same = choose(equal(item(0, offset + i - 1), item(1, i - 1)), std::move(same), boolean(false));
        return same;
    }
    if (element && !element->is_integer())
        return std::nullopt;
    const auto less = [&](Term x, Term y) {
        return Term::primitive(PrimOp::Less, element->integer_type(), {std::move(x), std::move(y)});
    };
    if (model == K::IsSorted) {
        Term sorted = boolean(true);
        for (std::uint32_t i = left; i > 1; --i)
            sorted = choose(less(item(0, i - 1), item(0, i - 2)), boolean(false), std::move(sorted));
        return sorted;
    }
    if (model == K::LexicographicalCompare) {
        Term before = boolean(left < right);
        for (std::uint32_t i = std::min(left, right); i > 0; --i) {
            const Term a = item(0, i - 1);
            const Term b = item(1, i - 1);
            before = choose(equal(a, b), std::move(before), less(a, b));
        }
        return before;
    }
    return std::nullopt;
}

} // namespace

std::optional<kernel::Term> computed_value(const source::LibraryCall& library, const std::vector<kernel::Type>& types,
                                           const std::vector<kernel::Term>& args, const kernel::Type& result) {
    const K model = library.container;
    if (library.operation != source::LibraryOperation::ComputeValue || library.projection != 0 ||
        types.size() != args.size())
        return std::nullopt;
    if (model == K::RotateLeft || model == K::RotateRight)
        return rotation(model, types, args, result);
    if (model == K::ByteSwap)
        return types.size() == 1 ? reversed_bytes(types.front(), args.front(), result) : std::nullopt;
    if (source::is_bit_query(model))
        return types.size() == 1 ? bit_query(model, types.front(), args.front(), result) : std::nullopt;
    if (source::array_operation(model) != K::Count && result != Type{kernel::kBoolean})
        return std::nullopt;
    if (source::is_array_algorithm(model))
        return algorithm(source::array_operation(model), types, args, result);
    if (types.size() != 2)
        return std::nullopt;
    if (types.front().is_float())
        return floating_test(model, types, args);
    return integer_test(model, types, args);
}

} // namespace cppl::obligations::detail
