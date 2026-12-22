// SPEC: PURE-001, PURE-002, PURE-005, PURE-007, ARITH-011, EQ-001, EQ-002, EQ-004, EQ-005, EQ-007
#include <cstdio>

pure unsigned capped(unsigned x) {
    if (x <= 10u)
        return x;
    return 10u;
}
pure unsigned forward_local(unsigned x) {
    unsigned y = x;
    return y;
}
pure unsigned shifted(unsigned x) {
    unsigned y = x;
    y = y + 4u;
    return y;
}
pure unsigned multiple(unsigned x, unsigned y) {
    unsigned n = y;
    if (x != 0u) {
        n = y + 1u;
        if (y == 0u)
            return 7u;
    }
    return n;
}
law cap(unsigned x)
    proves (capped(x) <= 10u);
law bound_zero()
    proves (capped(0u) == 0u)
{
    refl;
}
law bound_high()
    proves (capped(15u) == 10u)
{
    refl;
}
law moved(unsigned x)
    proves (forward_local(x) == x)
{
    refl;
}
law changed(unsigned x)
    proves (shifted(x) == x + 3u)
{
    refl;
}
law values()
    proves (multiple(0u, 3u) == 3u && multiple(1u, 0u) == 7u && multiple(1u, 3u) == 4u);

pure unsigned composed(unsigned x) {
    unsigned local = capped(x);
    local = shifted(local);
    return local;
}
pure unsigned wrapped(unsigned x) {
    unsigned y = x + 1u;
    return y - 1u;
}
pure bool small(unsigned x) {
    bool first = x < 5u;
    if (first)
        return true;
    return x == 5u;
}
law all_wrapped(unsigned x)
    proves (Eq<unsigned>(wrapped(x), x))
{
    refl;
}
law composed_bound(unsigned x)
    proves (composed(x) <= 13u);
law exact_cap(unsigned x)
    expects (x <= 10u)
    proves (Eq<unsigned>(capped(x), x));
law capped_other_way(unsigned x)
    expects (x > 10u)
    proves (Eq<unsigned>(10u, capped(x)));
law bool_arms()
    proves (small(0u) && small(5u) && !small(7u));
proof transport(unsigned x, unsigned y, unsigned z)
    proves (Eq<unsigned>(x, y) ==> Eq<unsigned>(y, z) ==> Eq<unsigned>(composed(z), composed(x)))
{
    assume left : Eq<unsigned>(x, y);
    assume right : Eq<unsigned>(y, z);
    rewrite left;
    rewrite right;
    refl;
}
verified unsigned wrapper(unsigned x)
    ensures (result == composed(x) && result <= 13u)
{
    return composed(x);
}
int main() {
    std::printf("%u %u %u %u %u %u %u %u\n", wrapper(0u), wrapper(42u), wrapped(~0u) == ~0u ? 1u : 0u, multiple(0u, 3u),
                multiple(1u, 0u), multiple(1u, 3u), small(5u) ? 1u : 0u, small(7u) ? 1u : 0u);
}
