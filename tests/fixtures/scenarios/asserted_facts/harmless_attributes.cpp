// SPEC: DECLCOVER-021
// These attributes change how code is laid out or what is warned about, and
// nothing a function computes.

__attribute__((noinline)) verified unsigned true_noinline(unsigned x)
    ensures (result == x)
{
    return x;
}

__attribute__((cold)) verified unsigned true_cold(unsigned x)
    ensures (result == x)
{
    return x;
}

[[nodiscard]] verified unsigned true_nodiscard(unsigned x)
    ensures (result == x)
{
    return x;
}

[[deprecated("use the other one")]] verified unsigned true_marked_deprecated(unsigned x)
    ensures (result == x)
{
    return x;
}

verified unsigned true_unused_parameter(unsigned x, [[maybe_unused]] unsigned y)
    ensures (result == x)
{
    return x;
}

verified unsigned true_likely_branch(unsigned x)
    ensures (result <= 1u)
{
    if (x == 0u) [[unlikely]] {
        return 0u;
    }
    return 1u;
}

verified unsigned true_fallthrough(unsigned x)
    ensures (result <= 3u)
{
    unsigned n = 0u;
    switch (x) {
        case 0u:
            n = 1u;
            [[fallthrough]];
        case 1u:
            n = n + 1u;
            break;
        default:
            n = 3u;
    }
    return n;
}
