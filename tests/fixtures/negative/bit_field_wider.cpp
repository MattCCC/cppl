// SPEC: CONSTRUCT-122, DECLCOVER-011
// Padding cannot force a smaller value or flip a Boolean.

struct Wide {
    unsigned char code : 9;
    unsigned tag : 4;
};

struct Flag {
    bool set : 2;
    unsigned tag : 4;
};

verified unsigned code_of(Wide wide)
    ensures (result < 255u)
{
    return wide.code;
}

verified bool set_of(Flag flag)
    ensures (result != flag.set)
{
    return flag.set;
}

enum Phase { first, last = 2 };

struct Packed {
    Phase phase : 4;
};

verified int packed_code(Packed value)
    ensures (result < 2)
{
    return value.phase;
}

int main() {
    Wide wide{1u, 2u};
    Flag flag{true, 3u};
    return static_cast<int>(code_of(wide)) + (set_of(flag) ? 1 : 0);
}
