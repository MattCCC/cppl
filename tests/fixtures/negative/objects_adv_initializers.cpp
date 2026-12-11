// SPEC: CONTRACT-011, CLASS-004, DEFINEDBEHAVIOR-010, DECLCOVER-011
// Members are initialized in declaration order, so a braced mem-initializer
// that reads a member declared after it reads one not yet initialized. A
// bit-field holds only the values of its width, whether its mem-initializer
// names it, braces it, or initializes a member class holding it, and so does
// one of enumeration type, signed or not. Each is refused; the accepted twin
// is `fixtures/objects_adversarial.cpp`.
struct Point {
    unsigned x;
    unsigned y = 7u;
};

struct Later {
    Point from;
    Point to;

    verified Later(unsigned start)
        expects (start < 100u)
        ensures (from.x == start) : from{start, to.x},
          to{0u, 0u} {}
};

struct Bits {
    unsigned low : 3;
    unsigned high : 5;
};

struct Direct {
    unsigned low : 3;
    unsigned rest;

    verified Direct(unsigned x)
        expects (x < 20u)
        ensures (low == x && rest == 0u) : low(x),
          rest(0u) {}
};

struct Member {
    Bits bits;
    unsigned c;

    verified Member(unsigned x)
        expects (x < 20u)
        ensures (bits.low == x && c == 0u) : bits{x, 0u},
          c(0u) {}
};

struct Braced {
    unsigned low : 3;

    verified Braced(unsigned x)
        expects (x < 20u)
        ensures (low == x) : low{x} {}
};

enum Sign : int { zero = 0, one = 1 };

struct Signs {
    Sign sign : 1;
};

verified bool stored_sign()
    ensures (result)
{
    Signs s{zero};
    s.sign = one;
    return s.sign == one;
}

int main() {
    return 0;
}
