// A read that names a binding needs exactly the bound that the binding states (SPEC.md SCHEMA-076,
// SCHEMA-077, SCHEMA-086). `r` bounds the index `length(a)` and not `length(b)`. Accepted twin: the Law
// `reached` of typed_quotient_bindings.cpp.

@quotient Length(@Seq<@Z> a, @Seq<@Z> b) = size(a) == size(b);
@lift length(Length a) : @N = size(a);

law below(Length a, @Seq<@Z> s, @N n)
    expects (h : length(a) < n, g : n < size(s))
    proves (length(a) < size(s));
law wrong(Length a, Length b, @Seq<@Z> s, @N n, @Z z)
    expects (h : length(a) < n, g : n < size(s), k : forall(@N i){i < size(s) ==> s[i] == z})
    proves (length(a) < n)
{
    let r = below(a, s, n);
    let v : at(s, length(b), r) == z = {
    }
    exact h;
}

int main() {
    return 0;
}
