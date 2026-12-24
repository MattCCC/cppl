// Only a binding without a proposition speaks about representatives. A proposition written beside it
// observes a quotient value by a lift or by equality, as every other one does (SPEC.md SCHEMA-077,
// SCHEMA-086). Accepted twin: the Law `counted` of typed_quotient_bindings.cpp, which writes `length(b)`.

@quotient Length(@Seq<@Z> a, @Seq<@Z> b) = size(a) == size(b);

law observed(Length a, Length b)
    expects (h : a == b)
    proves (b == a)
{
    let r = LengthSymmetric(a, b);
    let s : size(b) == size(a) = r;
    exact r;
}

int main() {
    return 0;
}
