// What a binding states over the carriers relates the values it names and no others, so the automation
// proves nothing about a third one from it (SPEC.md SCHEMA-075, SCHEMA-077, SCHEMA-086). Accepted twin: the
// Law `counted` of typed_quotient_bindings.cpp.

@quotient Length(@Seq<@Z> a, @Seq<@Z> b) = size(a) == size(b);
@lift length(Length a) : @N = size(a);

law wrong(Length a, Length b, Length c, @N n)
    expects (h : a == b, g : length(b) == n)
    proves (length(c) == n)
{
    let r = lengthIndependent(a, b);
}

int main() {
    return 0;
}
