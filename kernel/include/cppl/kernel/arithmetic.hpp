#pragma once

#include "cppl/kernel/context.hpp"
#include "cppl/kernel/term.hpp"
#include "cppl/kernel/types.hpp"

#include <compare>
#include <cstdint>
#include <expected>
#include <vector>

namespace cppl::kernel {

// A total order on terms, decided by structure alone. Wherever the kernel must
// choose one arrangement of equal things, it chooses by this order, so the
// choice never depends on addresses, hashing or construction history.
[[nodiscard]] std::strong_ordering compare(const Term& lhs, const Term& rhs);

// One term of a polynomial: `coefficient` times the product of `factors`.
//
// A factor is a normal term of the polynomial's type that is not itself ring
// arithmetic: a variable, a comparison, a selection. Factors are kept sorted by
// compare(), with repetition for powers. At a machine type the coefficient is a
// residue modulo 2^width, held as a value in 0..2^width-1; at `@Z` it is the
// integer itself, of magnitude at most kUnboundedMagnitude. It is never zero.
struct Monomial {
    std::vector<Term> factors;
    Wide coefficient = 0;

    friend bool operator==(const Monomial&, const Monomial&) = default;
};

// An element of the ring of integers modulo 2^width over opaque factors, or of
// the ring of integers itself at `@Z`.
//
// Two's-complement addition, subtraction and multiplication of `type` are that
// ring's operations whatever the signedness, so every identity of a commutative
// ring holds of them exactly; at `@Z` they are exact arithmetic. Monomials are
// distinct and ordered by degree, then by their factors; `constant` is a
// residue at a machine type and an integer at `@Z`, like a coefficient.
struct Polynomial {
    IntType type;
    std::vector<Monomial> monomials;
    Wide constant = 0;

    friend bool operator==(const Polynomial&, const Polynomial&) = default;
};

// Reads a term already in normal form as a polynomial of `type`.
[[nodiscard]] std::expected<Polynomial, CoreError> polynomial(const Term& normal, IntType type,
                                                              const CoreLimits& limits);

// The canonical term denoting `polynomial`. Reading it back yields the same
// polynomial, which is what makes normalization idempotent.
[[nodiscard]] Term render(const Polynomial& polynomial);

// The product of `monomial`'s factors alone, as the term the rendering uses.
[[nodiscard]] Term render_factors(const IntType& type, const std::vector<Term>& factors);

// The normal form of a primitive whose operands are already normal
// (SPEC.md 7.1). Arithmetic is put in polynomial normal form; comparisons,
// negation and selection are put in canonical form and folded where their value
// is determined. Every rewrite is an identity of the machine semantics.
[[nodiscard]] std::expected<Term, CoreError> normalize_primitive(PrimOp op, IntType type, std::vector<Term> operands,
                                                                 const CoreLimits& limits, std::uint64_t& steps);

// The integer a coefficient or constant of `type` denotes as a value of the
// type: a machine residue read in the type's range, or the `@Z` integer itself.
[[nodiscard]] Wide value_of(const IntType& type, Wide coefficient);

// The integer value of a literal, read at its own type: the residue of its
// value read in a machine type's range, or its value at `@Z`.
[[nodiscard]] Wide literal_integer(const Literal& literal);

} // namespace cppl::kernel
