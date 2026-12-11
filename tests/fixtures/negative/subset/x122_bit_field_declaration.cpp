// SPEC: CONSTRUCT-122, DECLCOVER-011
// RFC 0022: the refused twin of subset/x122_bit_field_declaration.cpp (bit-field
// declaration), the same program with one thing changed, so the construct is
// shown modeled rather than passed over.

struct Flags {
    unsigned ready : 1;
    unsigned rest : 31;
};

verified unsigned probe(Flags flags)
    ensures (result < 1u)
{
    return flags.ready;
}

int main() {
    return probe(Flags{1u, 0u}) == 1u ? 0 : 1;
}
