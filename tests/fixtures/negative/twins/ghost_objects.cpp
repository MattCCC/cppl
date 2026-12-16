// SPEC: GHOST-001, GHOST-002
// The twin of `ghost_objects.cpp`: a ghost object holds what it recorded, not
// what the program wrote since, and one declared without a value says nothing.

struct Span {
    unsigned low;
    unsigned high;
};

verified unsigned advanced(const Span& span)
    expects (span.low <= span.high)
    ensures (result == span.high)
{
    Span current = span;
    ghost Span entry = current;
    while (current.low < current.high)
        invariant (current.low <= span.high && current.high == span.high && entry.low == current.low)
    {
        current.low = current.low + 1u;
    }
    return current.low;
}

verified unsigned counted(unsigned n)
    ensures (result == n)
{
    ghost unsigned unread;
    unsigned i = 0u;
    while (i < n)
        invariant (i <= n && unread == unread)
    {
        ++i;
    }
    return i;
}

int main() {
    return 0;
}
