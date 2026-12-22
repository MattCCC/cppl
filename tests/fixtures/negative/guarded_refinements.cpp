// SPEC: EQ-009 EQ-010 REFINE-003 REFINE-009 REFINE-011 REFINEOBL-004
type Positive = int where (self > 0);
type Through(int upper) = Positive where (self <= upper);

// Equal inputs leave every premise inactive.
law missing_edge(int a, int b, int c, int d, int e, int f, int r)
    expects ((a < b ==> r == 1) && (b < c ==> r == 2) && (c < d ==> r == 3) &&
             (d < e ==> r == 4) && (e < f ==> r == 5) && (f < a ==> r == 6))
    proves (r > 0);

// Each return violates a different conjunct of membership on one route.
verified Through<2> missing_base(int a, int b, int c, int d, int e, int f, int r)
    expects ((a < b && b < c && c < d && d < e && e < f ==> r == 1) &&
             (a >= b || b >= c || c >= d || d >= e || e >= f ==> r == 0))
{
    return r;
}

verified Through<2> missing_bound(int a, int b, int c, int d, int e, int f, int r)
    expects ((a < b && b < c && c < d && d < e && e < f ==> r == 3) &&
             (a >= b || b >= c || c >= d || d >= e || e >= f ==> r == 2))
{
    return r;
}
