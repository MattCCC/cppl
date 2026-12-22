// SPEC: EQ-007 PROOF-011 FORALL-001 DEP-007 PROOFFAIL-001
type Slot(unsigned length) = unsigned where (self < length);

// Even with n == m, knowing the predicate below k gives no proof below n.
// The premise is true when k == 1, but the goal is false at n == m == 2.
proof wrong_index(unsigned n, unsigned m, unsigned k)
    proves (Eq<unsigned>(n, m) ==>
            (forall (Slot<k> j) { j == 0u }) ==>
             forall (Slot<n> i) { i == 0u })
{
    assume same : Eq<unsigned>(n, m);
    assume slots : forall (Slot<k> j) { j == 0u };
    rewrite same;
    exact slots;
}

proof lift_bound(unsigned n, unsigned m)
    proves (Eq<unsigned>(n, m) ==> Eq<unsigned>(n + 1u, m + 1u))
{
    assume same : Eq<unsigned>(n, m);
    rewrite same;
    refl;
}

// A named proof of an implication cannot supply the conclusion unconditionally.
proof missing_equality(unsigned n, unsigned m)
    proves ((forall (Slot<m + 1u> j) { j == 0u }) ==>
             forall (Slot<n + 1u> i) { i == 0u })
{
    assume slots : forall (Slot<m + 1u> j) { j == 0u };
    rewrite lift_bound(n, m);
    exact slots;
}
