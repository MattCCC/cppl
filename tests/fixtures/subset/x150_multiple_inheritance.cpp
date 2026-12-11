// SPEC: CONSTRUCT-150, COVERAGE-053
// RFC 0022, the V1 verified subset: a verified body may use this construct, multiple inheritance,
// and it is modeled. Its refused twin is negative/subset/x150_multiple_inheritance.cpp.

struct Left {
    unsigned left;
};
struct Right {
    unsigned right;
};
struct Both : Left, Right {
    verified unsigned get_right() const
        ensures (result == right)
    {
        return right;
    }
};

int main() {
    const Both both{{2u}, {3u}};
    return both.get_right() == 3u ? 0 : 1;
}
