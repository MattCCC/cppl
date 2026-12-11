// Claims that an exit from an unsafe block does not support (SPEC.md 26,
// UNSAFE-005, C.11). Each exit leaves from the block's end state, where every
// place the block may have written is unknown, and a value it returns is
// unknown: every function here claims more than that, and every claim must be
// unresolved. The accepted counterparts are in `unsafe_exits.cpp`.
unsafe unsigned sample();

type Small = unsigned where (self < 10u);

struct Pair {
    unsigned a;
    unsigned b;
};

// The `break` path returns 0.
verified unsigned switched_one(unsigned x)
    ensures (result == 1u)
{
    switch (x) {
    case 1u:
        unsafe {
            if (sample() == 0u) {
                break;
            }
        }
        return 1u;
    }
    return 1u + 0u * x - 1u;
}

// The `goto` skips the assignment the claim rests on.
verified unsigned escaped(unsigned x)
    expects (x < 10u)
    ensures (result == 99u)
{
    unsigned r = x;
    unsafe {
        goto done;
    }
    r = 99u;
done:
    return r;
}

// The value the block returns is unknown, and so is `x` after a block that
// names it.
verified unsigned given(unsigned x)
    ensures (result == x)
{
    unsafe {
        if (sample() == 0u) {
            return x;
        }
    }
    return x;
}

// The `break` may leave the loop before `i` reaches `n`.
verified unsigned stopped_early(unsigned n)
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
            if (sample() == 0u) {
                break;
            }
        }
    }
    return i;
}

// The block names `i`, so the `continue` path owes the invariant and the
// decrease at a value nothing establishes.
verified unsigned havocked_continue(unsigned n)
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
            i = sample();
            if (i == 0u) {
                continue;
            }
        }
    }
    return i;
}

// A record the block returns is unknown member by member.
verified Pair paired_wrong(unsigned x)
    ensures (result.a == x)
{
    unsafe {
        if (sample() == 0u) {
            return Pair{x, x};
        }
    }
    return Pair{x, x};
}

// A returned value owes the result type's refinement, which nothing
// establishes of the value the block returns.
verified Small small(unsigned x)
    expects (x < 10u)
{
    unsafe {
        if (sample() == 0u) {
            return 3u;
        }
    }
    return x;
}

int main() {
    return 0;
}
