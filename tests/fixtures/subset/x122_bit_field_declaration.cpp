// SPEC: CONSTRUCT-122, DECLCOVER-011
// RFC 0022, the V1 verified subset: a verified body may use this construct,
// bit-field declaration, and it is modeled. Its refused twin is
// negative/subset/x122_bit_field_declaration.cpp.

struct Flags {
    unsigned ready : 1;
    unsigned rest : 31;
};

verified unsigned probe(Flags flags)
    ensures (result <= 1u)
{
    return flags.ready;
}

int main() {
    return probe(Flags{1u, 0u}) == 1u ? 0 : 1;
}
