// SPEC: STORAGE-006, CONSTRUCT-121, DEFINEDBEHAVIOR-013
union Word {
    unsigned code;
    int count;
    unsigned stamp;
};

verified unsigned fill(Word& w)
    ensures (result == 12u)
{
    w.code = 5u;
    w.stamp = w.code + 7u;
    return w.stamp;
}

verified int replace(Word& w)
    ensures (result == -2)
{
    w.code = 1u;
    w.count = -3;
    w.count = w.count + 1;
    return w.count;
}

verified unsigned shift(unsigned n, Word& w)
    expects (n < 20u)
    ensures (result == n + 1u)
{
    w.code = n;
    w.stamp = w.code + 1u;
    return w.stamp;
}

int main() {
    Word w{2u};
    if (fill(w) != 12u || w.stamp != 12u)
        return 1;
    if (shift(7u, w) != 8u || w.stamp != 8u)
        return 2;
    return replace(w) == -2 && w.count == -2 ? 0 : 1;
}
