// SPEC: INDUCT-001, INDUCT-003, INDUCT-005, PROOFSRC-004
// The finite prefix contains its first element and is closed up to bound.
// The two false alternatives cannot establish the enclosing disjunction.
law prefix_right(@Set<@N> s, @N bound)
    expects (contains(s, @N(0)) && forall (@N m) { m < bound ==> contains(s, m) ==> contains(s, m + 1) })
    proves (0u == 1u || (1u == 2u || forall (@N n) { n <= bound ==> contains(s, n) }));

// For an unsigned subject the step need only cover predecessors below max.
law finite_left(@Set<unsigned> s)
    expects (contains(s, 0u) && forall (unsigned m) { m < ~0u ==> contains(s, m) ==> contains(s, m + 1u) })
    proves ((forall (unsigned n) { contains(s, n) }) || 0u == 1u);

int main() {
    return 0;
}
