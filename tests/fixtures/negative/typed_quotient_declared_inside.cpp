// The type of a term of a proof names no quotient in a type former either: no collection holds values of a quotient
// (SPEC.md SCHEMA-078, SCHEMA-086). Accepted twin: the Law `named` of
// `tests/fixtures/typed_quotient_constructions.cpp`, whose binding has the carrier type.

@quotient Length(@Seq<@Z> a, @Seq<@Z> b) = size(a) == size(b);
@lift length(Length a) : @N = size(a);

law declared(Length a, Length b)
    expects (h : a == b)
    proves (length(a) == length(b))
{
    let s : @Seq<Length> = @Seq<Length>{};
    exact lengthIndependent(a, b);
}

int main() {
    return 0;
}
