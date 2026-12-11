// Control leaving an unsafe block (SPEC.md 26, UNSAFE-003, UNSAFE-005, C.11,
// COVERAGE-040; TRUST.md TCB-UNSAFE-003).
//
// An unsafe block runs as the ordinary C++ it is, and its own `return`, `goto`,
// `break` or `continue` may leave it at a moment nothing checked chooses. Each
// such exit is a path of its own, taken or not as an unknown condition says,
// leaving from the block's end state: every place the block may have written is
// unknown on it, as after the block. It owes what that jump owes anywhere, and
// a value it returns is unknown within the function's result type. Each
// contract here holds on every exit as well as on the way through, for partial
// correctness only, since a block need not return. `tests/e2e/unsafe_exits.sh`
// drives it; the refused counterparts are `negative/unsafe_exit*.cpp`, driven by
// `negative/unsafe_boundary.sh`.
#include <cstdio>

unsigned samples = 0u;

// Alternates between 0 and 1, so each exit below is taken on some call and not
// on another.
unsafe unsigned sample() {
    ++samples;
    return samples % 2u;
}

struct Pair {
    unsigned a;
    unsigned b;
};

// A `break` out of the block leaves the switch, and what follows it holds.
verified unsigned switched(unsigned x)
    ensures (result <= 1u)
{
    switch (x) {
        case 1u:
            unsafe {
                if (sample() == 1u) {
                    break;
                }
            }
            return 1u;
    }
    return 0u;
}

// A `goto` out of the block skips the reset; `r` is not one the block names,
// so it holds `x` on that path.
verified unsigned jumped(unsigned x)
    expects (x < 10u)
    ensures (result < 10u)
{
    unsigned r = x;
    unsafe {
        if (sample() == 1u) {
            goto done;
        }
    }
    r = 0u;
done:
    return r;
}

// A `return` out of a void function's block owes the postcondition there.
verified void touched(unsigned x)
    expects (x < 10u)
{
    unsafe {
        if (sample() == 1u) {
            return;
        }
    }
}

// A `continue` out of the block ends the iteration: it owes the invariant and
// the measure's decrease at the values the iteration reached.
verified unsigned counted(unsigned n)
    expects (n < 100u)
    ensures (result == n)
{
    unsigned i = 0u;
    while (i < n)
        invariant (i <= n)
        decreases (n - i)
    {
        ++i;
        unsafe {
            if (sample() == 1u) {
                continue;
            }
        }
    }
    return i;
}

// A `break` out of the block leaves the loop early, and only what every exit
// from the loop establishes is used after it.
verified unsigned stopped(unsigned n)
    expects (n < 100u)
    ensures (result <= n)
{
    unsigned i = 0u;
    while (i < n)
        invariant (i <= n)
        decreases (n - i)
    {
        ++i;
        unsafe {
            if (sample() == 1u) {
                break;
            }
        }
    }
    return i;
}

// A `goto` to a label inside the block stays inside it.
verified unsigned inside(unsigned x)
    ensures (result == x)
{
    unsafe {
        goto skip;
        sample();
skip:;
    }
    return x;
}

// A `break` or `continue` of a loop or switch inside the block, and a `goto`
// to a label inside it, stay in it: the loop runs to `n`.
verified unsigned kept(unsigned n)
    expects (n < 100u)
    ensures (result == n)
{
    unsigned i = 0u;
    while (i < n)
        invariant (i <= n)
        decreases (n - i)
    {
        ++i;
        unsafe {
            for (unsigned j = 0u; j < 3u; ++j) {
                if (sample() == 1u) {
                    break;
                }
                continue;
            }
            switch (sample()) {
                case 1u:
                    break;
                default:
                    goto settled;
            }
settled:;
        }
    }
    return i;
}

// A value the block returns is unknown, but within its type.
verified unsigned within_range(unsigned x)
    ensures (result <= 4294967295u)
{
    unsafe {
        if (sample() == 1u) {
            return sample() + 7u;
        }
    }
    return x;
}

// A record returned from inside the block is unknown member by member.
verified Pair paired(unsigned x)
    ensures (result.b <= 4294967295u)
{
    unsafe {
        if (sample() == 1u) {
            return Pair{x, x + 1u};
        }
    }
    return Pair{x, x};
}

int main() {
    const unsigned first = switched(1u);
    const unsigned second = switched(1u);
    const unsigned third = jumped(4u);
    const unsigned fourth = jumped(4u);
    touched(3u);
    const unsigned fifth = counted(5u);
    const unsigned sixth = stopped(5u);
    const unsigned seventh = inside(8u) + kept(3u) - 3u;
    const unsigned eighth = within_range(2u);
    const Pair ninth = paired(6u);
    std::printf("%u %u %u %u %u %u %u %u %u %u %u\n", first, second, third, fourth, fifth, sixth, seventh, eighth,
                ninth.a, ninth.b, samples);
    return 0;
}
