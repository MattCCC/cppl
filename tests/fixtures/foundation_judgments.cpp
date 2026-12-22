// SPEC: PROP-002 PROOF-003 PROOF-007 FORALL-001 EQ-007 DEP-003 DEP-007
// SPEC: INDUCT-001 INDUCT-002 INDUCT-003 INDUCT-005 LOOP-002 CONTRACT-001
// SPEC: CONTRACT-002 CONTRACT-009 VERIFIED-008 VERIFIED-009 EXCEPT-001
type Slot(unsigned length) = unsigned where (self < length);

// A rewrite can open n without opening the quantified conclusion.
proof zero_plus(unsigned n)
    proves (Eq<unsigned>(0u + n, n))
{
    refl;
}

proof all_slots(unsigned n)
    proves (forall (Slot<n> i) { Eq<unsigned>(i + n, n + i) })
{
    refl;
}

proof first_rewrite(unsigned n)
    proves (forall (Slot<0u + n> i) { Eq<unsigned>(i + (0u + n), (0u + n) + i) })
{
    rewrite zero_plus(n);
    exact all_slots(n);
}

// Transport the whole guarded proposition, including its index, beneath a binder.
proof transport_slots(unsigned n, unsigned m)
    proves (Eq<unsigned>(n, m) ==>
            (forall (Slot<m> j) { Eq<unsigned>(j + m, m + j) }) ==>
             forall (Slot<n> i) { Eq<unsigned>(i + n, n + i) })
{
    assume same : Eq<unsigned>(n, m);
    assume slots : forall (Slot<m> j) { Eq<unsigned>(j + m, m + j) };
    rewrite same;
    exact slots;
}

// A named proof must consume its premise in the outer scope as well.
proof lift_bound(unsigned n, unsigned m)
    proves (Eq<unsigned>(n, m) ==> Eq<unsigned>(n + 1u, m + 1u))
{
    assume same : Eq<unsigned>(n, m);
    rewrite same;
    refl;
}

proof transport_by_proof(unsigned n, unsigned m)
    proves (Eq<unsigned>(n, m) ==>
            (forall (Slot<m + 1u> j) { j == 0u }) ==>
             forall (Slot<n + 1u> i) { i == 0u })
{
    assume same : Eq<unsigned>(n, m);
    assume slots : forall (Slot<m + 1u> j) { j == 0u };
    rewrite lift_bound(n, m);
    exact slots;
}

proof guarded_application(unsigned n, unsigned i)
    proves ((forall (Slot<n> j) { j == 0u }) ==> i < n ==> i == 0u)
{
    assume all_zero : forall (Slot<n> j) { j == 0u };
    assume member : i < n;
    apply all_zero(i);
    exact member;
}

// The induction hypothesis and the adjacent equality are both needed.
proof unsigned_chain(unsigned k, unsigned n)
    proves ((forall (unsigned j) { k * (j + 1u) == k * j }) ==> k * n == 0u)
{
    assume step : forall (unsigned j) { k * (j + 1u) == k * j };
    induction n {
        zero => {
            refl;
        }

        successor(p) => {
            assume ih : k * p == 0u;
            rewrite step(p);
            exact ih;
        }
    }
}

proof natural_chain(@N k, @N n)
    proves ((forall (@N j) { k * (j + 1) == k * j }) ==> k * n == 0)
{
    assume step : forall (@N j) { k * (j + 1) == k * j };
    induction n {
        zero => {
            refl;
        }

        successor(p) => {
            assume ih : k * p == 0;
            rewrite step(p);
            exact ih;
        }
    }
}

verified auto advance(const unsigned n, const Slot<n> i) -> Slot<n>
    expects (i + 1u < n)
    ensures (result == i + 1u)
{
    return i + 1u;
}

verified auto last(const unsigned n, const Slot<n> start, bool fail) -> Slot<n>
    ensures (result + 1u == n && result >= old(start))
{
    if (fail)
        throw 7;
    unsigned i = start;
    while (i + 1u < n)
        invariant (start <= i && i < n)
        decreases (n - i)
    {
        i = advance(n, i);
        continue;
    }
    return i;
}

int main() {
    if (last(1u, 0u, false) != 0u || last(8u, 2u, false) != 7u || last(4294967295u, 4294967293u, false) != 4294967294u)
        return 1;
    try {
        (void)last(2u, 1u, true);
    } catch (int code) {
        return code == 7 ? 0 : 2;
    }
    return 3;
}
