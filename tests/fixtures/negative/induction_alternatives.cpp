// SPEC: INDUCT-001, INDUCT-003, INDUCT-005, PROOFSRC-004
// An empty set satisfies closure without the base case.
law missing_base(@Set<@N> s, @N bound)
    expects (forall (@N m) { m < bound ==> contains(s, m) ==> contains(s, m + 1) })
    proves (0u == 1u || (1u == 2u || forall (@N n) { n <= bound ==> contains(s, n) }));

// The last step is missing. A set can omit the maximum.
law missing_step(@Set<unsigned> s)
    expects (contains(s, 0u) && forall (unsigned m) { m < ~0u - 1u ==> contains(s, m) ==> contains(s, m + 1u) })
    proves ((forall (unsigned n) { contains(s, n) }) || 0u == 1u);

int main() {
    return 0;
}
