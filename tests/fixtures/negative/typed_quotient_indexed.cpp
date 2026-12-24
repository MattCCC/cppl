// The type of a parameter names no value of a quotient: `@Fin<size(a)>` would be another type for another
// representative of `a` (SPEC.md SCHEMA-086). Accepted twin: `indexed` over the carrier in
// `tests/fixtures/typed_quotient_observations.cpp`.

@quotient Length(@Seq<@Z> a, @Seq<@Z> b) = size(a) == size(b);

law indexed(Length a, @Fin<size(a)> i, @Fn<@N, @Prop> P)
    expects (h : P(value(i)))
    proves (P(value(i)));

int main() {
    return 0;
}
