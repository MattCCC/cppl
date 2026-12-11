// SPEC: CONSTRUCT-081
// RFC 0022: the refused twin of subset/x081_pack_expansion.cpp (pack expansion), the
// same program with one thing changed, so the construct is shown modeled rather than
// passed over: each argument the expansion passes owes the callee's precondition.

verified unsigned sum(unsigned a, unsigned b)
    expects (a <= 1000u && b <= 1000u)
    ensures (result == a + b)
{
    return a + b;
}

template <typename... Values>
verified unsigned probe(Values... values)
    expects (((values <= 2000u) && ...))
    ensures (result == (values + ...))
{
    return sum(values...);
}

int main() {
    return probe(1u, 2u) == 3u ? 0 : 1;
}
