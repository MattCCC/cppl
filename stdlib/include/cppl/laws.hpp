#pragma once

// Standard property Laws (docs/DEVELOPER_GUIDE.md, "4.3. Standard property
// Laws"). Each macro declares one ordinary Law about the functions it is given,
// stated in the usual form of the property. The compiler proves it like any
// other Law, or refuses it: nothing here is assumed, and a property that cannot
// be proven fails the compile (SPEC.md LAW-001, LAW-002).
//
//     CPPL_LAW_COMMUTATIVE(max_commutes, int, max_of);
//
// The Law's parameters are named x, y and z, so the functions and bounds a macro
// is given must not use those names. A parameter type that is a refinement type
// restricts the Law to the values it admits. Write the Law out by hand for any
// other shape, such as a function of more arguments.

// The macros expand to C++L, which clang-format would rewrite as C++ (a clause
// such as `proves (P)` read as a call). cppl-format checks this file instead.
// clang-format off

// f(x, y) == f(y, x).
#define CPPL_LAW_COMMUTATIVE(name, T, f) law name(T x, T y) proves (f(x, y) == f(y, x))

// f(f(x, y), z) == f(x, f(y, z)).
#define CPPL_LAW_ASSOCIATIVE(name, T, f) law name(T x, T y, T z) proves (f(f(x, y), z) == f(x, f(y, z)))

// Applying f twice gives what applying it once gives.
#define CPPL_LAW_IDEMPOTENT(name, T, f) law name(T x) proves (f(f(x)) == f(x))

// f keeps the order of its arguments: x <= y gives f(x) <= f(y).
#define CPPL_LAW_MONOTONE(name, T, f) law name(T x, T y) expects (x <= y) proves (f(x) <= f(y))

// Every value is related to itself by r.
#define CPPL_LAW_REFLEXIVE(name, T, r) law name(T x) proves (r(x, x))

// r(x, y) gives r(y, x).
#define CPPL_LAW_SYMMETRIC(name, T, r) law name(T x, T y) expects (r(x, y)) proves (r(y, x))

// r(x, y) and r(y, z) give r(x, z).
#define CPPL_LAW_TRANSITIVE(name, T, r) law name(T x, T y, T z) expects (r(x, y) && r(y, z)) proves (r(x, z))

// No value satisfies both p and q.
#define CPPL_LAW_EXCLUSIVE(name, T, p, q) law name(T x) proves (!(p(x) && q(x)))

// decode undoes encode: decode(encode(x)) == x.
#define CPPL_LAW_ROUND_TRIP(name, T, encode, decode) law name(T x) proves (decode(encode(x)) == x)

// Two implementations agree on every argument: f(x) == g(x).
#define CPPL_LAW_EQUIVALENT(name, T, f, g) law name(T x) proves (f(x) == g(x))

// f maps the range [low, high] into itself.
#define CPPL_LAW_PRESERVES_BOUNDS(name, T, f, low, high) \
    law name(T x) expects (low <= x && x <= high) proves (low <= f(x) && f(x) <= high)

// clang-format on
