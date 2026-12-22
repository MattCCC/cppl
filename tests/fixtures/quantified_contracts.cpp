// SPEC: FORALL-001, CONTRACT-001, CONTRACT-002, CONTRACT-008, CONTRACT-009,
// CONTRACT-010, CONTRACTCOMP-001, VERIFIED-014, VERIFIED-020, CLASS-008,
// CLASS-009, LOOP-002,
// LOOP-005, LOOP-006, CORRECT-002. Each link belongs to the same instance.
verified unsigned chain(unsigned a, unsigned b, unsigned c, unsigned x)
    expects (forall (unsigned k) { k == x ==> (a <= k && k <= b && b <= c) })
    ensures (result <= c)
{
    return a;
}
verified unsigned two(unsigned a, unsigned b, unsigned c, unsigned x, unsigned y)
    expects (forall (unsigned k) { forall (unsigned j) { (k == x + 1u && y == j) ==> (a <= k && k <= b && b <= j && j <= c) } })
    ensures (result <= c)
{
    return a;
}
verified unsigned stages(unsigned a, unsigned b, unsigned c, unsigned x, unsigned y)
    expects (forall (unsigned k) { k == x ==> (forall (unsigned j) { j == y ==> (a <= k && k <= b && b <= j && j <= c) }) })
    ensures (result <= c)
{
    return a;
}
verified unsigned given(unsigned a, unsigned b, unsigned c, unsigned x)
    expects (a <= x && x <= b && b <= c)
    ensures (forall (unsigned k) { x == k ==> (result <= k && k <= b && b <= c) })
{
    return a;
}
verified unsigned check(unsigned a, unsigned c)
    expects (a <= c)
    ensures (result <= c)
{
    return a;
}
verified unsigned client(unsigned a, unsigned b, unsigned c, unsigned x)
    expects (a <= x && x <= b && b <= c)
    ensures (result <= c)
{
    unsigned v = given(a, b, c, x);
    return check(v, c);
}
verified unsigned loop(unsigned a, unsigned b, unsigned c, unsigned x, unsigned n)
    expects (a <= x && x <= b && b <= c)
    ensures (result <= c)
{
    unsigned v = a;
    unsigned i = 0u;
    while (i < n)
        invariant (i <= n && (forall(unsigned k) { k == x ==> (v <= k && k <= b && b <= c) }))
        decreases (n - i)
    {
        if (v == 0u) {
            ++i;
            continue;
        }
        v = given(a, b, c, x);
        ++i;
    }
    return check(v, c);
}
struct Interval {
    unsigned low;
    unsigned middle;
    unsigned high;
    verified void reset(unsigned x)
        ensures (forall (unsigned k) { k == x ==> (low <= k && k <= middle && middle <= high) })
    {
        low = 0u;
        middle = x;
        high = x;
    }
    verified unsigned from_reset(unsigned x)
        ensures (result <= high)
    {
        reset(x);
        return low;
    }
    verified unsigned left(unsigned x) const
        expects (forall (unsigned k) { k == x ==> (low <= k && k <= middle && middle <= high) })
        ensures (result <= high)
    {
        return low;
    }
    verified unsigned next(unsigned x)
        expects (forall (unsigned k) { k == x ==> (low <= k && k <= middle && middle <= high) })
        ensures (low <= high && result == low)
    {
        low = left(x);
        return low;
    }
};
int main() {
    Interval range{1u, 4u, 5u};
    return chain(2u, 5u, 6u, 3u) == 2u && two(2u, 5u, 9u, 2u, 7u) == 2u && client(2u, 4u, 5u, 3u) == 2u &&
                   loop(2u, 4u, 5u, 3u, 2u) == 2u && loop(0u, 4u, 5u, 3u, 2u) == 0u &&
                   stages(2u, 5u, 9u, 3u, 7u) == 2u && range.next(3u) == 1u && range.from_reset(6u) == 0u &&
                   range.high == 6u
               ? 0
               : 1;
}
