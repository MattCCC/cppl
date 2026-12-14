#pragma once

#include <cstdint>
#include <string>
#include <utility>
#include <variant>
#include <vector>

namespace cppl::kernel {

enum class Signedness : std::uint8_t { Signed, Unsigned };

// Integers wide enough for everything the arithmetic procedures meet: values,
// coefficients and wrap multiples of 64-bit types, and their products with
// certificate multipliers. Every operation on them is overflow-checked, and an
// overflow rejects rather than wraps.
//
// `__int128` is a compiler extension, which -Wpedantic reports. The project
// keeps -Wpedantic and marks the two uses instead: `__extension__` states that
// this one is deliberate. Every other use of 128-bit arithmetic goes through
// these two aliases rather than naming the extension again.
__extension__ using Wide = __int128;
__extension__ using WideUnsigned = unsigned __int128;

// Truncating division and remainder of `Wide`, computed in 64-bit pieces.
//
// Targets whose compiler runtime is not linked in (clang targeting the MSVC ABI
// on Windows) have no 128-bit division helper, so `Wide` values are never
// divided with `/` or `%` directly. `denominator` must not be zero.
[[nodiscard]] Wide divide(Wide numerator, Wide denominator);
[[nodiscard]] Wide remainder(Wide numerator, Wide denominator);

// An integer type: a machine integer type of exactly `width` value bits with
// the stated signedness, width 1..64, or the unbounded integers of `@Z`
// (`kMathInteger`, width 0, signed). The formal core never exchanges one for
// the other: a machine value reaches `@Z` only through an explicit `convert`,
// and a value of `@Z` reaches a machine type only through one that wraps
// (SPEC.md 19.1, 29 "Machine arithmetic", KERNEL.md 3).
struct IntType {
    std::uint16_t width = 0;
    Signedness signedness = Signedness::Signed;

    friend bool operator==(const IntType&, const IntType&) = default;
};

// The mathematical integers, `@Z` (SPEC.md 19.1): every integer is a value,
// and wrapping into the type is the identity. `@N` is not a core type; the
// elaborator states it as `@Z` with its nonnegativity (KERNEL.md 3).
inline constexpr IntType kMathInteger{0, Signedness::Signed};

// The magnitude no value of `@Z` the kernel holds exceeds: 2^127 - 1, so that
// negating one never overflows. A literal beyond it is malformed, and a fold or
// coefficient that would leave it rejects the evidence (KERNEL.md 14): the
// bound limits what the kernel can state, never what a value of `@Z` is.
inline constexpr Wide kUnboundedMagnitude = static_cast<Wide>((WideUnsigned{1} << 127U) - 1U);

// Whether the type is a machine integer type: width 1..64, either signedness.
bool is_machine(const IntType& type);

// Whether the type is `@Z`.
bool is_unbounded(const IntType& type);

// Whether this core can represent the type at all: a machine type or `@Z`.
// Any other width, and width 0 unsigned, is not supported and is rejected
// rather than approximated.
bool is_supported(const IntType& type);

// The lowest representable value of a machine type.
//
// These are `Wide` because a 64-bit unsigned type's greatest value, 2^64-1,
// does not fit an `int64_t`. Returning it narrowed would make the core's idea
// of a type's range disagree with the machine's.
//
// `@Z` has no least or greatest value: for it, and for any unsupported type,
// both return 0, and every caller that can meet `@Z` decides it first.
Wide minimum_value(const IntType& type);

// The highest representable value of a machine type.
Wide maximum_value(const IntType& type);

// Whether `value` is a value of the type: within its range for a machine type,
// within kUnboundedMagnitude for `@Z`.
bool is_representable(const IntType& type, Wide value);

// Two's-complement reduction of `value` into a machine type; `value` itself
// for `@Z`, whose range is every integer.
Wide wrap_into(const IntType& type, Wide value);

struct Type;

// An abstract value with a finite signature of total logical observations.
// Identity is nominal; the signature is also part of type identity. Neither
// storage nor a C++ representation is exposed to the kernel.
struct ValueType {
    std::string identity;
    std::vector<Type> projections;

    friend bool operator==(const ValueType&, const ValueType&) = default;
};

// A homogeneous finite indexed domain: `extent` components, every one of type
// `element`. Unlike `ValueType`, whose signature is a fixed heterogeneous list
// selected at a constant position, this domain is observed at a position that
// is itself a term (FOUNDATIONS.md 45).
//
// The extent is part of type identity, so a domain of 4 and a domain of 8 are
// different types and no value of one is a value of the other. It is a count
// rather than a term because a formal type must be comparable without proof;
// a symbolic C++ extent is carried by the bounds obligation, not by the type.
struct IndexedType {
    std::vector<Type> element; // exactly one, a vector because Type is incomplete here
    Wide extent = 0;

    friend bool operator==(const IndexedType&, const IndexedType&) = default;
};

// The IEEE 754 binary interchange formats a float type may have (RFC 0030):
// binary32 and binary64, C++'s `float` and `double` on an IEC 559 target. No
// other format is a core type (KERNEL.md 2).
enum class FloatFormat : std::uint8_t { Binary32, Binary64 };

// `float(F)`: the values of the format as `formal/rocq/FloatOps.v` has them --
// two signed zeros, two signed infinities, one NaN with neither sign nor
// payload, and the finite values. Never a real number, and distinct from every
// integer type: a value reaches an integer type only through `ftrunc`, and an
// integer reaches it only through `fof_int` (RFC 0030, SPEC.md FLOAT-002).
struct FloatType {
    FloatFormat format = FloatFormat::Binary64;

    friend bool operator==(const FloatType&, const FloatType&) = default;
};

struct Type {
    std::variant<IntType, ValueType, IndexedType, FloatType> node;

    static Type integer(std::uint16_t width, Signedness signedness) {
        return Type{IntType{width, signedness}};
    }

    static Type value(std::string identity, std::vector<Type> projections = {}) {
        return Type{ValueType{std::move(identity), std::move(projections)}};
    }

    static Type indexed(Type element, Wide extent) {
        return Type{IndexedType{{std::move(element)}, extent}};
    }

    static Type floating(FloatFormat format) {
        return Type{FloatType{format}};
    }

    [[nodiscard]] bool is_float() const noexcept {
        return std::holds_alternative<FloatType>(node);
    }

    [[nodiscard]] bool is_value() const noexcept {
        return std::holds_alternative<ValueType>(node);
    }

    [[nodiscard]] bool is_indexed() const noexcept {
        return std::holds_alternative<IndexedType>(node);
    }

    [[nodiscard]] bool is_integer() const noexcept {
        return std::holds_alternative<IntType>(node);
    }

    // Requires is_integer().
    [[nodiscard]] const IntType& integer_type() const {
        return std::get<IntType>(node);
    }

    friend bool operator==(const Type&, const Type&) = default;
};

// Includes structural bounds: malformed recursive signatures fail closed.
bool is_supported(const Type& type);

// The decimal form of a `Wide`. `std::to_string` has no 128-bit overload, so
// values outside `int64_t` would otherwise be unprintable or truncated.
std::string describe(Wide value);

std::string describe(const IntType& type);
std::string describe(FloatFormat format);
std::string describe(const Type& type);

} // namespace cppl::kernel
