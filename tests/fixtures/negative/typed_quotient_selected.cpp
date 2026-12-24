// A choice between two values of a quotient is one, and a match is not: its arms are values of the carrier, so
// `head` would observe a representative (SPEC.md SCHEMA-086). Accepted twin: `selected` over the carrier in
// `tests/fixtures/typed_quotient_observations.cpp`.

@inductive Light { Stop; Go; Wait; }
@quotient Length(@Seq<@Z> a, @Seq<@Z> b) = size(a) == size(b);
@def head(@Seq<@Z> s, @Z d) : @Z = @N(0) < size(s) ? s[@N(0)] : d;

law selected(Light l, Length a, Length b, @Z d, @Z z)
    expects (h : head(match(l) { Stop => a, Go => b, Wait => a }, d) == z)
    proves (z == head(match(l) { Stop => a, Go => b, Wait => a }, d));

int main() {
    return 0;
}
