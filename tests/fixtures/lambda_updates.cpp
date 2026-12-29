// SPEC: EXPR-029, CONSTRUCT-078, VERIFIED-030
verified unsigned prefix(unsigned& n)
    ensures (n == old(n) + 1u && result == n)
{
    auto read = [saved = ++n]() {
        return saved;
    };
    read();
    return read();
}

verified unsigned postfix(unsigned n)
    ensures (result == n)
{
    auto read = [saved = n--]() {
        return saved;
    };
    auto copy = read;
    return copy();
}

verified int decremented(int n)
    expects (n > 0)
    ensures (result == n - 1)
{
    auto read = [saved = --n]() {
        return saved;
    };
    return read();
}

verified unsigned constructed()
    ensures (result == 6u)
{
    unsigned n = 5u;
    auto read = [saved = n++]() {
        return saved;
    };
    return n;
}

int main() {
    unsigned n = 42u;
    return prefix(n) == 43u && n == 43u && postfix(0u) == 0u && decremented(6) == 5 && constructed() == 6u ? 0 : 1;
}
