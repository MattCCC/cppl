// Sequences of one size are equal in `Length`, so a sequence that is built from such a value tells equal ones
// apart, and a Law builds none (SPEC.md SCHEMA-085, SCHEMA-086). Accepted twin: the Law `additive`, which observes
// the lift `joined`, in `tests/fixtures/typed_quotient_constructions.cpp`.

@quotient Length(@Seq<@Z> a, @Seq<@Z> b) = size(a) == size(b);
@lift length(Length a) : @N = size(a);

law constructed(Length a, Length b)
    proves (size(concat(a, b)) == length(a) + length(b));

int main() {
    return 0;
}
