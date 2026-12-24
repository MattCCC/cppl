// `Stop` and `Wait` are equal in `Moving`, and a match tells them apart, so a Law does not match on a value of
// the quotient (SPEC.md SCHEMA-086). Accepted twins: `matched` over the carrier and the lift `speed` of
// `tests/fixtures/typed_quotient_observations.cpp`.

@inductive Light { Stop; Go; Wait; }
@quotient Moving(Light a, Light b) =
    match(a) { Stop => @Z(0), Go => @Z(1), Wait => @Z(0) } == match(b) { Stop => @Z(0), Go => @Z(1), Wait => @Z(0) };

law matched(Moving l, @Z z)
    expects (h : match(l) { Stop => @Z(0), Go => @Z(1), Wait => @Z(2) } == z)
    proves (z == match(l) { Stop => @Z(0), Go => @Z(1), Wait => @Z(2) });

int main() {
    return 0;
}
