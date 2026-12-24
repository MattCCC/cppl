// SPEC: EQ-009 EQ-010 FORALL-001 PROOF-002 REFINE-003 REFINE-007 REFINE-009
// SPEC: REFINE-011 REFINE-014 REFINE-015 REFINE-017 REFINEOBL-004 DEP-007
type Positive = int where (self > 0);
type Through(int upper) = Positive where (self <= upper);

// At least one edge holds. The last edge follows by transitivity only
// after the other five comparisons have all failed.
law cycle(int a, int b, int c, int d, int e, int f, int r)
    expects ((a < b ==> r == 1) && (b < c ==> r == 2) && (c < d ==> r == 3) && (d < e ==> r == 4) &&
             (e < f ==> r == 5) && (f <= a ==> r == 6))
    proves (r > 0);

law guarded(int a, int b, int c, int d, int e, int f, int r)
    expects ((a < b && b < c && c < d && d < e && e < f ==> r == 1) &&
             (a >= b || b >= c || c >= d || d >= e || e >= f ==> r == 2))
    proves (r > 0);

verified Through<2> classify(int a, int b, int c, int d, int e, int f, int r)
    expects ((a < b && b < c && c < d && d < e && e < f ==> r == 1) &&
             (a >= b || b >= c || c >= d || d >= e || e >= f ==> r == 2))
{
    return r;
}

int main() {
    return classify(1, 2, 3, 4, 5, 6, 1) == 1 && classify(1, 2, 3, 4, 5, 5, 2) == 2 ? 0 : 1;
}
