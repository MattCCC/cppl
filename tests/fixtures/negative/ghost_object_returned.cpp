// SPEC: GHOST-002
// A member of a ghost object leaves the program with the object.
struct Span {
    unsigned low;
    unsigned high;
};

verified unsigned lower(const Span& span)
    ensures (result == span.low)
{
    ghost Span entry = span;
    return entry.low;
}

int main() {
    return static_cast<int>(lower(Span{2u, 3u}));
}
