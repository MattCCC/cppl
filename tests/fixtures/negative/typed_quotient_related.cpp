// The parameters of a relation are carrier values, and the result of a lift is a value of its quotient there, from
// which nothing is built (SPEC.md SCHEMA-085, SCHEMA-086). Accepted twin: the lift `thrice` of
// `tests/fixtures/typed_quotient_constructions.cpp`, whose body sees the carrier value of that result.

@quotient Length(@Seq<@Z> a, @Seq<@Z> b) = size(a) == size(b);
@lift doubled(Length a) : Length = concat(a, a);
@quotient Thrice(@Seq<@Z> a, @Seq<@Z> b) = size(concat(doubled(a), a)) == size(concat(doubled(b), b));

law self(Thrice a)
    proves (a == a);

int main() {
    return 0;
}
