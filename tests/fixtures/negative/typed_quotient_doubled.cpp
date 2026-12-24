// A lift that returns the sequence it builds from its parameter returns another one for another value of the same
// size, so it does not respect the relation (SPEC.md SCHEMA-087). Accepted twin: the lift `joined` of
// `tests/fixtures/typed_quotient_constructions.cpp`, whose result is a value of the quotient.

@quotient Length(@Seq<@Z> a, @Seq<@Z> b) = size(a) == size(b);
@lift doubled(Length a) : @Seq<@Z> = concat(a, a);

law leaked(Length a, Length b)
    expects (h : a == b)
    proves (doubled(a) == doubled(b));

int main() {
    return 0;
}
