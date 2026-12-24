// The function that is `a` at every argument hands a representative of `a` to `heading`, so the body of a
// function is no value of a quotient (SPEC.md SCHEMA-086). Accepted twin: `repeated` over the carrier in
// `tests/fixtures/typed_quotient_observations.cpp`.

@quotient Length(@Seq<@Z> a, @Seq<@Z> b) = size(a) == size(b);
@def heading(@Fn<@N, @Seq<@Z>> rows) : @N = size(rows(@N(0)));

law repeated(Length a, @N n)
    expects (h : heading(lambda(@N i){a}) == n)
    proves (n == heading(lambda(@N i){a}));

int main() {
    return 0;
}
