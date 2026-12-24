// A proposition written beside a binding without one compares a quotient value with a value of that
// quotient and not with a value of the carrier (SPEC.md SCHEMA-077, SCHEMA-086). Accepted twin: the Law
// `around` of typed_quotient_bindings.cpp.

@quotient Length(@Seq<@Z> a, @Seq<@Z> b) = size(a) == size(b);

law compared(Length a, Length b, @Seq<@Z> s)
    expects (h : a == b)
    proves (b == a)
{
    let r = LengthSymmetric(a, b);
    let t : a == s ==> s == a = {
    }
    exact r;
}

int main() {
    return 0;
}
