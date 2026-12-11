// SPEC: CONSTRUCT-122, DECLCOVER-011, MEM-007
// A bit-field of a union shares its one storage with every other member, which
// this implementation does not model: the bit-field is refused by name, whether
// the union is named or a struct's anonymous member.

union Word {
    unsigned low : 8;
    unsigned whole;
};

struct Tagged {
    unsigned tag : 2;
    union {
        unsigned small : 4;
        unsigned large;
    };
};

verified unsigned low_of(Word word)
    ensures (result <= 255u)
{
    return word.low;
}

verified unsigned small_of(Tagged tagged)
    ensures (result <= 15u)
{
    return tagged.small;
}

int main() {
    Word word{};
    word.whole = 7u;
    Tagged tagged{};
    return static_cast<int>(low_of(word) + small_of(tagged));
}
