// Refused twin of fixtures/feature_interactions.cpp (tests/negative/refused_twins.sh): the same
// program, except that the existential precondition of power_of_two lets its
// witness reach 32, so the shift's count is not shown to be in range.
// The features of 1.1.0 used together (SPEC.md EXISTS-003, EXISTS-005,
// DEFINEDBEHAVIOR-004, ARITH-008, PROOF-012; RFC 0023, RFC 0024).
//
// An existential precondition bounds a shift's count and excludes a path that
// throws; a caller owes it at the call; a scoped enumeration is read as its
// underlying type and shifted; and existential evidence is named by a proof
// `let`. Every claim holds in every language mode. Its refusals, one change
// each, are `negative/feature_interactions.sh`; its twin is
// `negative/twins/feature_interactions.cpp`.

#include <cstdio>

enum class Level : unsigned char { low = 1, high = 200 };

// SPEC: EXISTS-005
// The witness bounds `x`, so the path that throws is never reached, and the
// returning path owes the postcondition.
verified unsigned halve_even(unsigned x)
    expects (exists (unsigned y) { Eq<unsigned>(x, y + y) && y < 1000u })
    ensures (result <= x)
{
    if (x >= 2000u) {
        throw 1;
    }
    return x / 2u;
}

// SPEC: EXISTS-003
// The caller owes the existential at the call, witnessed by `n`.
verified unsigned halve_twice(unsigned n)
    expects (n < 1000u)
    ensures (result <= n + n)
{
    return halve_even(n + n);
}

// SPEC: DEFINEDBEHAVIOR-004, EXISTS-005
// The shift's count is in range because the witness is.
verified unsigned power_of_two(unsigned k)
    expects (exists (unsigned m) { Eq<unsigned>(k, m) && m < 33u })
    ensures (true)
{
    return 1u << k;
}

// SPEC: ARITH-008
// A scoped enumeration read as its underlying type and shifted.
verified unsigned char level_bits(Level level)
    ensures (result < 16)
{
    return static_cast<unsigned char>(static_cast<unsigned char>(level) >> 4);
}

// SPEC: PROOF-012, EXISTS-005
// Existential evidence named by a proof `let`: an assumed premise, and the
// evidence of a proof declaration applied to it.
proof kept(unsigned x)
    proves ((exists (unsigned y) { Eq<unsigned>(x, y + 1u) }) ==> exists (unsigned y) { Eq<unsigned>(x, y + 1u) })
{
    assume h : exists(unsigned y){Eq<unsigned>(x, y + 1u)};
    let e : exists(unsigned y){Eq<unsigned>(x, y + 1u)} = h;
    exact e;
}

proof kept_through_let(unsigned x)
    proves ((exists (unsigned y) { Eq<unsigned>(x, y + 1u) }) ==> exists (unsigned y) { Eq<unsigned>(x, y + 1u) })
{
    assume h : exists(unsigned y){Eq<unsigned>(x, y + 1u)};
    let k : (exists(unsigned y){Eq<unsigned>(x, y + 1u)}) ==> exists(unsigned y){Eq<unsigned>(x, y + 1u)} = kept(x);
    apply k;
    exact h;
}

int main() {
    std::printf("%u %u %u %u\n", halve_even(14u), halve_twice(21u), power_of_two(4u),
                static_cast<unsigned>(level_bits(Level::high)));
    return 0;
}
