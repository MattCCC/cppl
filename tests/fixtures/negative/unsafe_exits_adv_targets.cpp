// Where an exit from an unsafe block goes, attacked (SPEC.md UNSAFE-005, C.11,
// INTERACT-018; TRUST.md TCB-UNSAFE-003). A `continue` out of a block inside a
// switch inside a loop starts the next iteration, skipping what follows the
// switch, so the invariant must be refused there. A `break`, a `goto` and a
// switch's `break` out of a block that hands a pointer to unverified code
// reach a read of it after the block, where its capability is gone, and a
// `goto` into a statement after the block is not modeled; each is refused by
// name. The accepted counterparts are in `unsafe_exits_adversarial.cpp`.
unsigned samples = 0u;

unsafe unsigned sample() noexcept {
    ++samples;
    return samples % 2u;
}

void release(unsigned* p);

verified unsigned skipped(unsigned n)
    expects (n < 10u)
    ensures (result == n)
{
    unsigned i = 0u;
    unsigned seen = 0u;
    while (i < n)
        invariant (i <= n && seen == i)
        decreases (n - i)
    {
        i = i + 1u;
        switch (i) {
            default:
                unsafe {
                    if (sample() == 1u) {
                        continue;
                    }
                }
                break;
        }
        seen = seen + 1u;
    }
    return seen;
}

verified unsigned after_break(unsigned* p)
    expects (readable(p))
    ensures (result == result)
{
    unsigned i = 0u;
    while (i < 1u)
        invariant (i <= 1u)
        decreases (1u - i)
    {
        i = i + 1u;
        unsafe {
            release(p);
            if (sample() == 1u) {
                break;
            }
        }
    }
    return *p;
}

verified unsigned after_goto(unsigned* p)
    expects (readable(p))
    ensures (result == result)
{
    unsafe {
        release(p);
        if (sample() == 1u) {
            goto read;
        }
    }
    return 0u;
read:
    return *p;
}

verified unsigned after_switch(unsigned* p, unsigned x)
    expects (readable(p))
    ensures (result == result)
{
    switch (x) {
        case 0u:
            unsafe {
                release(p);
                if (sample() == 1u) {
                    break;
                }
            }
            return 0u;
        default:
            break;
    }
    return *p;
}

verified unsigned into_nested(unsigned x)
    ensures (result == 2u)
{
    unsigned y = 0u;
    unsafe {
        if (sample() == 1u) {
            goto inner;
        }
    }
    y = 1u;
    {
inner:
        y = y + 1u;
    }
    return y;
}
