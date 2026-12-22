// SPEC: EXISTS-004, INDUCT-001, INDUCT-005. A step without the base
// cannot establish even the prefix of length one.
law missing_base(@Set<@N> s, @N bound)
    expects (forall (@N m) { m < bound ==> contains(s, m) ==> contains(s, m + 1) })
    proves (exists (@N k) { k == bound && forall (@N n) { n <= k ==> contains(s, n) } });

int main() {
    return 0;
}
