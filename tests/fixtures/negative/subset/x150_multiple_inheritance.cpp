// SPEC: CONSTRUCT-150, COVERAGE-053
// RFC 0022: the refused twin of subset/x150_multiple_inheritance.cpp (multiple inheritance), the same program
// with one thing changed, so the construct is shown modeled rather than passed over.

struct Left {
    unsigned left;
};
struct Right {
    unsigned right;
};
struct Both : Left, Right {
    verified unsigned get_right() const
        ensures (result == left)
    {
        return right;
    }
};

int main() {
    const Both both{{2u}, {3u}};
    return both.get_right() == 3u ? 0 : 1;
}
