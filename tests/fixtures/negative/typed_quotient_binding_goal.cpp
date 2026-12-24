// What a binding states over the carriers closes the goal only where it is the goal (SPEC.md SCHEMA-074,
// SCHEMA-077, SCHEMA-086). Accepted twin: the Law `turned` of typed_quotient_bindings.cpp.

@quotient Length(@Seq<@Z> a, @Seq<@Z> b) = size(a) == size(b);

law wrong(Length a, Length b, Length c)
    expects (g : a == b)
    proves (a == c)
{
    let r = LengthSymmetric(a, b);
    exact r;
}

int main() {
    return 0;
}
