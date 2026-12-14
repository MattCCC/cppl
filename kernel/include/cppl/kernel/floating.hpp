#pragma once

#include "cppl/kernel/context.hpp"
#include "cppl/kernel/proposition.hpp"
#include "cppl/kernel/term.hpp"
#include "cppl/kernel/types.hpp"

#include <compare>
#include <cstdint>
#include <expected>
#include <optional>
#include <span>
#include <vector>

// The kernel's evaluation of a float primitive on literals (RFC 0030, "The
// evaluation (fixed)"): a transcription, function by function and under the
// same names, of formal/rocq/FloatEncode.v, FloatCell.v and FloatKernel.v,
// where each primitive is proven to give the encoding of the model's value
// (`kadd_correct` ... `ktrunc_correct`). Every integer stays within 128 bits
// by a proven bound (`kadd_width`, `kmul_width`, `kdiv_width`, `norm_width`),
// and is still checked against it here: an intermediate leaving it makes the
// evaluation fail, never wrap (TRUST.md TCB-CORE-009). No host floating-point
// arithmetic is used anywhere (TCB-CORE-008).
namespace cppl::kernel::floating {

// FloatRound.v's `format`: significand bits, the exponent of the least
// subnormal, and the spacing of the largest binade in units of it.
struct Format {
    std::int64_t prec = 0;
    std::int64_t emin = 0;
    std::int64_t gmax = 0;
};

[[nodiscard]] Format format_of(FloatFormat f);

// FloatEncode.v: the weight of the exponent field's least bit, the exponent
// field of the infinities and NaN, the weight of the sign bit, and the sign
// bit of sign `s`.
[[nodiscard]] std::uint64_t hp(FloatFormat f);
[[nodiscard]] std::uint64_t top(FloatFormat f);
[[nodiscard]] std::uint64_t span(FloatFormat f);
[[nodiscard]] std::uint64_t sbit(FloatFormat f, bool s);

// In the format's width, and a NaN only as the one NaN (`canonicalb`).
[[nodiscard]] bool canonicalb(FloatFormat f, std::uint64_t b);

// The fields of an encoding and the operand a finite one holds (FloatKernel.v).
[[nodiscard]] bool fsign(FloatFormat f, std::uint64_t b);
[[nodiscard]] std::uint64_t fexp(FloatFormat f, std::uint64_t b);
[[nodiscard]] std::uint64_t ffrac(FloatFormat f, std::uint64_t b);
[[nodiscard]] std::uint64_t kfin_m(FloatFormat f, std::uint64_t b);
[[nodiscard]] std::int64_t kfin_q(FloatFormat f, std::uint64_t b);

enum class KClass : std::uint8_t { CNaN, CInf, CZero, CFin };

[[nodiscard]] KClass classify(FloatFormat f, std::uint64_t b);
[[nodiscard]] std::uint64_t knan(FloatFormat f);
[[nodiscard]] std::uint64_t kinf(FloatFormat f, bool s);

// The primitives on canonical encodings. Empty only when an intermediate
// leaves its proven bound.
[[nodiscard]] std::optional<std::uint64_t> kadd(FloatFormat f, std::uint64_t x, std::uint64_t y);
[[nodiscard]] std::optional<std::uint64_t> kneg(FloatFormat f, std::uint64_t x);
[[nodiscard]] std::optional<std::uint64_t> ksub(FloatFormat f, std::uint64_t x, std::uint64_t y);
[[nodiscard]] std::optional<std::uint64_t> kmul(FloatFormat f, std::uint64_t x, std::uint64_t y);
[[nodiscard]] std::optional<std::uint64_t> kdiv(FloatFormat f, std::uint64_t x, std::uint64_t y);
[[nodiscard]] std::optional<std::uint64_t> kof_int(FloatFormat f, Wide n);
[[nodiscard]] std::optional<std::uint64_t> kconvert(FloatFormat g, FloatFormat f, std::uint64_t x);

// The order of two encodings, or empty when they are unordered: either is
// NaN (`kcompare`).
[[nodiscard]] std::optional<std::strong_ordering> kcompare(FloatFormat f, std::uint64_t x, std::uint64_t y);

[[nodiscard]] bool ksignbit(FloatFormat f, std::uint64_t x);

// `wrap(T, ktrunc f x)`: the value truncated toward zero, reduced into the
// machine integer type `target` by two's complement, 0 for a value that is not
// finite. A shift that reaches the type's width leaves 0 (`shift_wrap`), so
// the truncated value itself, up to 2^1024, is never formed. Empty only when
// `target` is not a machine integer type.
[[nodiscard]] std::optional<Wide> ktrunc_wrap(FloatFormat f, std::uint64_t x, const IntType& target);

} // namespace cppl::kernel::floating

namespace cppl::kernel {

// The type of `flit(F, b)`: `float(F)` when `b` is canonical (RFC 0030, "The
// term formers"). A non-canonical literal is malformed.
[[nodiscard]] std::expected<Type, CoreError> float_literal_type(const FloatLiteral& literal);

// The type of `fprim(op, T, ts)` whose arguments have `arguments` types.
[[nodiscard]] std::expected<Type, CoreError> float_primitive_type(FloatOp op, const Type& annotation,
                                                                  std::span<const Type> arguments);

// The normal form of a float primitive whose operands are already normal
// (RFC 0030, KERNEL.md 9): on literal operands, the primitive's value; the
// operands of `fadd` and `fmul` otherwise in term order (`fadd_comm`,
// `fmul_comm`). Nothing else folds or rewrites: no identity of the reals
// holds of the model.
[[nodiscard]] std::expected<Term, CoreError> normalize_float_primitive(FloatOp op, const Type& annotation,
                                                                       std::vector<Term> operands);

// The number of rows of the float lemma table: every row is below it
// (formal/rocq/FloatFacts.v's `float_rows` and `float_row_beyond`).
inline constexpr std::uint32_t kFloatRows = 51;

// Row `row` of the float lemma table at `types` (formal/rocq/FloatFacts.v's
// `float_row`), or nothing when no row has that number and those types.
[[nodiscard]] std::optional<Proposition> float_row(std::uint32_t row, std::span<const Type> types);

} // namespace cppl::kernel
