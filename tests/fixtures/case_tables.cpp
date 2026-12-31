// SPEC: VERIFIED-008
// A callee states its result as a table, one case for each of twenty-four
// arguments, and a caller claims what holds in every case. Nothing orders the
// results, so the claim is reached only by taking the cases, one after another
// in a chain: taken as so many independent splits they are more than a search
// may leave open. A second callee states the table only of a switch that is
// on, and its caller, which knows the switch is on, has the cases concluded
// from that before it takes them. A third states, of the switch again, cases
// that are each a product: the caller's bound needs every one of them supposed
// as a premise of its own, since arithmetic alone does not bound a product it
// meets inside a conclusion. One more caller bounds the argument instead of
// the result: where the first table's result is its greatest, every case before
// the one that states it is refuted in turn. The refused twins are in
// `negative/case_tables_false_claims.cpp`.
#include <cstdio>

verified unsigned code(unsigned k)
    expects (k < 24u)
    ensures ((k == 0u ==> result == 11u) && (k == 1u ==> result == 48u) && (k == 2u ==> result == 85u) &&
             (k == 3u ==> result == 25u) && (k == 4u ==> result == 62u) && (k == 5u ==> result == 2u) &&
             (k == 6u ==> result == 39u) && (k == 7u ==> result == 76u) && (k == 8u ==> result == 16u) &&
             (k == 9u ==> result == 53u) && (k == 10u ==> result == 90u) && (k == 11u ==> result == 30u) &&
             (k == 12u ==> result == 67u) && (k == 13u ==> result == 7u) && (k == 14u ==> result == 44u) &&
             (k == 15u ==> result == 81u) && (k == 16u ==> result == 21u) && (k == 17u ==> result == 58u) &&
             (k == 18u ==> result == 95u) && (k == 19u ==> result == 35u) && (k == 20u ==> result == 72u) &&
             (k == 21u ==> result == 12u) && (k == 22u ==> result == 49u) && (k == 23u ==> result == 86u))
{
    return k == 0u    ? 11u
           : k == 1u  ? 48u
           : k == 2u  ? 85u
           : k == 3u  ? 25u
           : k == 4u  ? 62u
           : k == 5u  ? 2u
           : k == 6u  ? 39u
           : k == 7u  ? 76u
           : k == 8u  ? 16u
           : k == 9u  ? 53u
           : k == 10u ? 90u
           : k == 11u ? 30u
           : k == 12u ? 67u
           : k == 13u ? 7u
           : k == 14u ? 44u
           : k == 15u ? 81u
           : k == 16u ? 21u
           : k == 17u ? 58u
           : k == 18u ? 95u
           : k == 19u ? 35u
           : k == 20u ? 72u
           : k == 21u ? 12u
           : k == 22u ? 49u
                      : 86u;
}

verified unsigned bounded(unsigned k)
    expects (k < 24u)
    ensures (result <= 95u)
{
    return code(k);
}

verified unsigned switched(unsigned k, bool on)
    expects (k < 24u)
    ensures (on ==> ((k == 0u ==> result == 11u) && (k == 1u ==> result == 48u) && (k == 2u ==> result == 85u) &&
                     (k == 3u ==> result == 25u) && (k == 4u ==> result == 62u) && (k == 5u ==> result == 2u) &&
                     (k == 6u ==> result == 39u) && (k == 7u ==> result == 76u) && (k == 8u ==> result == 16u) &&
                     (k == 9u ==> result == 53u) && (k == 10u ==> result == 90u) && (k == 11u ==> result == 30u) &&
                     (k == 12u ==> result == 67u) && (k == 13u ==> result == 7u) && (k == 14u ==> result == 44u) &&
                     (k == 15u ==> result == 81u) && (k == 16u ==> result == 21u) && (k == 17u ==> result == 58u) &&
                     (k == 18u ==> result == 95u) && (k == 19u ==> result == 35u) && (k == 20u ==> result == 72u) &&
                     (k == 21u ==> result == 12u) && (k == 22u ==> result == 49u) && (k == 23u ==> result == 86u)))
{
    return code(k);
}

verified unsigned bounded_when_on(unsigned k, bool on)
    expects (k < 24u && on)
    ensures (result <= 95u)
{
    return switched(k, on);
}

verified unsigned scaled(unsigned k, unsigned a, bool on)
    expects (k < 8u && a <= 100u)
    ensures (on ==> ((k == 0u ==> result == 1u * a * a) && (k == 1u ==> result == 2u * a * a) &&
                     (k == 2u ==> result == 3u * a * a) && (k == 3u ==> result == 4u * a * a) &&
                     (k == 4u ==> result == 5u * a * a) && (k == 5u ==> result == 6u * a * a) &&
                     (k == 6u ==> result == 7u * a * a) && (k == 7u ==> result == 8u * a * a)))
{
    return (k + 1u) * a * a;
}

verified unsigned scaled_when_on(unsigned k, unsigned a, bool on)
    expects (k < 8u && a <= 100u && on)
    ensures (result <= 80000u)
{
    return scaled(k, a, on);
}

verified unsigned greatest_at(unsigned k)
    expects (k < 24u)
    ensures (result >= 18u)
{
    if (code(k) == 95u) {
        return k;
    }
    return 18u;
}

int main() {
    std::printf("%u %u %u %u %u\n", bounded(0u), bounded(18u), bounded_when_on(18u, true),
                scaled_when_on(7u, 100u, true), greatest_at(18u));
    return 0;
}
