// SPEC: FORALL-001, PROOF-002, VERIFIED-014, ERASE-003.
law left(unsigned a, unsigned b, unsigned c, unsigned x, unsigned y)
    expects (forall (unsigned k) { (k == x + 1u || (k == y && b == 0u)) ==> (a <= k && k <= b && b <= c) })
    proves (a <= c);
law right(unsigned a, unsigned b, unsigned c, unsigned x, unsigned y)
    expects (forall (unsigned k) { ((k == y && b == 0u) || x + 1u == k) ==> (a <= k && k <= b && b <= c) })
    proves (a <= c);
law dependent(unsigned a, unsigned b, unsigned c, unsigned x)
    expects (forall (unsigned k) { k == x + 1u ==> forall (unsigned j) { j == k + 1u ==> (a <= k && k <= b && b <= j && j <= c) } })
    proves (a <= c);
law alternative(unsigned a, unsigned b, unsigned c, unsigned x)
    expects (forall (unsigned k) { k == x + 1u ==> ((a <= k && k <= c) || (a <= b && b <= c)) })
    proves (a <= c);
law guarded(unsigned a, unsigned b, unsigned c, unsigned x, unsigned y)
    expects (forall (unsigned k) { ((k == y && b == 0u) || x + 1u == k) ==> forall(unsigned j) { j == k + 1u ==> ((a <= k && k <= c) || (a <= b && b <= j && j <= c)) } })
    proves (a <= c);
law third(unsigned a, unsigned b, unsigned c, unsigned x)
    expects (forall (unsigned k) { k == x + 1u ==> forall (unsigned j) { j == k + 1u ==> forall (unsigned h) { h == j + 1u ==> (a <= k && k <= b && b <= j && j <= h && h <= c) } } })
    proves (a <= c);
law nested(unsigned a, unsigned b, unsigned c, unsigned x)
    expects (forall (unsigned k) { k == x + 1u ==> forall (unsigned j) { j == k + 1u ==> (a <= k && k <= b && b <= j && j <= c) } })
    proves (forall (unsigned i) { i <= a ==> i <= c });
verified unsigned bound(unsigned a, unsigned b, unsigned c, unsigned x, unsigned y)
    expects (forall (unsigned k) { ((k == y && b == 0u) || x + 1u == k) ==> forall(unsigned j) { j == k + 1u ==> ((a <= k && k <= c) || (a <= b && b <= j && j <= c)) } })
    ensures (result <= c)
{
    return a;
}
int main() {
    return bound(2u, 3u, 6u, 2u, 7u) == 2u && bound(4u, 4u, 5u, 2u, 7u) == 4u && bound(0u, 1u, 2u, ~0u, 9u) == 0u ? 0
                                                                                                                  : 1;
}
