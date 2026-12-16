// SPEC: CONSTRUCT-111, CONSTRUCT-112, CLASS-015, CONTRACT-011
// A member given a copy of a local keeps what the local held then: a write to
// the local afterwards does not reach it, so the claim below is false.
struct Point {
    unsigned x;
    unsigned y;
};

struct Box {
    Point corner;
    unsigned size;
};

verified unsigned copies_apart(Point point)
    ensures (result == 7u)
{
    Point other = point;
    const Box box{other, 3u};
    other.x = 7u;
    return box.corner.x;
}

int main() {
    return copies_apart(Point{1u, 2u}) == 1u ? 0 : 1;
}
