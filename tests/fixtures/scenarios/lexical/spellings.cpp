// SPEC: SRCCOMPAT-001, WORD-001
// Alternative tokens, spliced lines, names beyond ASCII and the bases of
// literals mean what C++ says they mean.

verified bool true_alternative_tokens(bool a, bool b)
    ensures (result == (a and not b))
{
    return a and not b;
}

veri\
fied unsi\
gned true_spliced_words(unsigned x)
    ens\
ures (result == x)
{
    return x;
}

verified unsigned true_name_beyond_ascii(unsigned größe)
    ensures (result == größe)
{
    return größe;
}

verified unsigned true_literals()
    ensures (result == 255u)
{
    return 0b1111'1111u;
}

verified unsigned true_other_bases()
    ensures (result == 30u)
{
    return 0x1'0u + 0'16u;
}

verified bool false_alternative_tokens(bool a, bool b)
    ensures (result == (a or b))
{
    return a and b;
}
