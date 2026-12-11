// A subscript's index computed by a call that writes what it is handed: the
// call's write is made before the element is selected, the element is any
// value its type admits, and the index owes its bound. A claim that reads
// the index before the call, a stronger claim about the element, and a
// second call past the end are each refused.

type Small = unsigned where (self < 10u);

verified unsigned next_index(unsigned& i)
    expects (i < 2u)
    ensures (i == old(i) + 1u && result == old(i))
{
    const unsigned was = i;
    ++i;
    return was;
}

verified unsigned before_call(unsigned x)
    expects (x < 10u)
    ensures (result == 1u)
{
    unsigned values[3] = {0u, 0u, 0u};
    unsigned i = 1u;
    values[next_index(i)] = x;
    return i;
}

verified unsigned stronger(unsigned x)
    expects (x < 10u)
    ensures (result < 9u)
{
    Small values[3] = {x, 0u, 0u};
    unsigned i = 0u;
    return values[next_index(i)];
}

verified unsigned past_end(unsigned x)
    expects (x < 10u)
    ensures (result == 3u)
{
    unsigned values[2] = {0u, 0u};
    unsigned i = 1u;
    values[next_index(i)] = x;
    values[next_index(i)] = x;
    return i;
}

int main() {
    return static_cast<int>(before_call(1u) + stronger(1u));
}
