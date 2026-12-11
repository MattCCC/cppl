// SPEC: CONTRACT-011, CLASS-004, DEFINEDBEHAVIOR-010
// Members are initialized in declaration order, whatever order the
// mem-initializers are written in, so `low` reads `high` before it holds a
// value.
struct Span {
    unsigned low;
    unsigned high;

    verified Span(unsigned base, unsigned width)
        ensures (high == base + width)
        : high(base + width), low(high - width)
    {
    }
};

int main() {
    const Span span(1u, 2u);
    return static_cast<int>(span.high) - 3;
}
