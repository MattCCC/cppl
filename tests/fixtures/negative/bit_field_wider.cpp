// SPEC: CONSTRUCT-122, DECLCOVER-011
// A bit-field wider than its type, whose extra bits are padding, is not
// modeled: neither a `bool` of more than one bit nor an `unsigned char` of
// more than eight.

struct Wide {
    unsigned char code : 9;
    unsigned tag : 4;
};

struct Flag {
    bool set : 2;
    unsigned tag : 4;
};

verified unsigned code_of(Wide wide)
    ensures (result <= 255u)
{
    return wide.code;
}

verified bool set_of(Flag flag)
    ensures (result == flag.set)
{
    return flag.set;
}

int main() {
    Wide wide{1u, 2u};
    Flag flag{true, 3u};
    return static_cast<int>(code_of(wide)) + (set_of(flag) ? 1 : 0);
}
