// Optional three-way differential run. Only this CPU translation unit calls
// the production operations. No GPU data enters a kernel API.
#include "cppl/kernel/context.hpp"
#include "cppl/kernel/floating.hpp"
#include "cppl/kernel/linear.hpp"
#include "cppl/kernel/proof.hpp"
#include "cppl/kernel/substitution.hpp"
#include "cppl/kernel/term.hpp"
#include "cppl/kernel/types.hpp"
#include "gpu.hpp"

#include <array>
#include <bit>
#include <compare>
#include <cstddef>
#include <cstdint>
#include <optional>
#include <stdexcept>
#include <variant>

namespace gpu {
namespace {
namespace k = cppl::kernel;
namespace fl = k::floating;
using k::Term;
using k::Wide;
using enum k::PrimOp;

Wide join(Word lo, Word hi) {
    return std::bit_cast<Wide>((k::WideUnsigned{hi} << 64) | lo);
}

Result division(Input input) {
    const auto [a, b, c, d] = input;
    const Wide n = join(a, b), divisor = join(c, d);
    if (divisor == 0 || (n == -k::kUnboundedMagnitude - 1 && divisor == -1))
        return {};
    const auto q = static_cast<k::WideUnsigned>(k::divide(n, divisor));
    const auto r = static_cast<k::WideUnsigned>(k::remainder(n, divisor));
    return {static_cast<Word>(q), static_cast<Word>(q >> 64), static_cast<Word>(r), static_cast<Word>(r >> 64), 1};
}

Result primitives(Input input) {
    const auto [x, y, width, s] = input;
    const k::IntType type{static_cast<std::uint16_t>(width), s ? k::Signedness::Signed : k::Signedness::Unsigned};
    const Word mask = static_cast<Word>((k::WideUnsigned{1} << width) - 1);
    const auto lhs = Term::literal(type, k::wrap_into(type, x));
    const auto rhs = Term::literal(type, k::wrap_into(type, y));
    constexpr std::array ops{AddWrap, SubWrap, MulWrap, AddFits, SubFits, MulFits, Quotient, Remainder, Less};
    Result result{};
    for (std::size_t i = 0; i < ops.size(); ++i) {
        const auto term = Term::primitive(ops[i], type, {lhs, rhs});
        const auto normal = k::normalize({}, term, {});
        if (!normal)
            throw std::runtime_error("integer fold failed");
        result[i] = static_cast<Word>(std::get<k::Literal>(normal->node).value) & mask;
    }
    return result;
}

template <class T> T checked(std::optional<T> result) {
    if (!result)
        throw std::runtime_error("floating operation left its bound");
    return *result;
}

Result floating(bool small, Input input) {
    using enum k::FloatFormat;
    using enum fl::KClass;
    const auto f = small ? Binary32 : Binary64;
    const auto [x, y, lo, hi] = input;
    const auto cmp = fl::kcompare(f, x, y);
    const auto cls = fl::classify(f, x);
    const std::array flags{cmp && *cmp == 0, cmp && *cmp < 0, cmp && *cmp <= 0,           !cmp,
                           cls == CNaN,      cls == CInf,     cls != CNaN && cls != CInf, fl::ksignbit(f, x)};
    Word predicates = 0;
    for (std::size_t i = 0; i < flags.size(); ++i)
        if (flags[i])
            predicates |= Word{1} << i;
    const auto trunc = checked(fl::ktrunc_wrap(f, x, {64, k::Signedness::Unsigned}));
    return {checked(fl::kadd(f, x, y)),
            checked(fl::ksub(f, x, y)),
            checked(fl::kmul(f, x, y)),
            checked(fl::kdiv(f, x, y)),
            checked(fl::kneg(f, x)),
            predicates,
            static_cast<Word>(trunc),
            checked(fl::kconvert(f, small ? Binary64 : Binary32, x)),
            checked(fl::kof_int(f, join(lo, hi)))};
}

// Like kernel/arithmetic_test.cpp, interpret only the generated ring fragment.
Word evaluate(const Term& term, Word x, Word y) {
    if (const auto* v = std::get_if<k::Var>(&term.node))
        return std::array{x, y}.at(v->index.value);
    if (const auto* l = std::get_if<k::Literal>(&term.node))
        return static_cast<Word>(l->value);
    const auto& p = std::get<k::Prim>(term.node);
    if (p.arguments.size() != 2)
        throw std::logic_error("unexpected normal form arity");
    const auto lhs = evaluate(p.arguments.at(0), x, y);
    const auto rhs = evaluate(p.arguments.at(1), x, y);
    if (p.op == AddWrap)
        return (lhs + rhs) % 16;
    if (p.op == SubWrap)
        return (lhs - rhs) % 16;
    if (p.op == MulWrap)
        return (lhs * rhs) % 16;
    throw std::logic_error("unexpected normal form operation");
}

Result substitution(Input input) {
    const auto [a, b, c, d] = input;
    constexpr k::IntType type{4, k::Signedness::Unsigned};
    const auto z = Term::variable(k::VarIndex{0});
    const auto y = Term::variable(k::VarIndex{1});
    const auto arg = Term::primitive(AddWrap, type, {z, Term::primitive(MulWrap, type, {Term::literal(type, a), y})});
    const auto body = Term::primitive(MulWrap, type,
                                      {Term::primitive(AddWrap, type, {z, Term::literal(type, b)}),
                                       Term::primitive(SubWrap, type, {z, Term::literal(type, c)})});
    const auto normal = k::normalize({}, k::instantiate(body, arg), {});
    if (!normal)
        throw std::runtime_error("substitution normalization failed");
    Result result{};
    for (unsigned i = 0; i < 256; ++i)
        if (evaluate(*normal, i % 16, i / 16) < d)
            result[i / 64] |= Word{1} << (i % 64);
    return result;
}

Result refutation(Input input) {
    const auto [a, b, m, n] = input;
    k::ArithmeticSystem system;
    system.variables.push_back({k::VariableRole::Value, {8, k::Signedness::Unsigned}, Term::variable(k::VarIndex{0})});
    system.constraints = {{{{0, 1}}, -Wide{a}}, {{{0, -1}}, Wide{b}}};
    const k::ArithmeticCertificate certificate{k::FarkasSum{{{0, Wide{m}}, {1, Wide{n}}}}};
    const auto refuted = k::refutes(system, certificate, {}).has_value();
    return {m - n, b * n - a * m, refuted, b > a ? 0 : a - b + 1};
}
} // namespace

Result kernel_reference(Kind kind, Input input) {
    switch (kind) {
        case Kind::machine:
            return primitives(input);
        case Kind::wide:
            return division(input);
        case Kind::binary32:
        case Kind::binary64:
            return floating(kind == Kind::binary32, input);
        case Kind::ring:
            return substitution(input);
        case Kind::certificate:
            return refutation(input);
    }
    throw std::logic_error("unknown kernel comparison");
}
} // namespace gpu
