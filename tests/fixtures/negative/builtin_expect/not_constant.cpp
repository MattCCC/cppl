// An expectation that reads what is no constant, or calls a function that is no
// constant one, is none, whatever value it has.
int next(int x) {
    return x + 1;
}

verified long read(int x, int y)
    ensures (result == x)
{
    const int copied = y;
    return __builtin_expect(x, copied);
}

verified long called(int x)
    ensures (result == x)
{
    return __builtin_expect(x, next(0));
}

verified long stated(int x)
    ensures (__builtin_expect(result == x, x * 0))
{
    return x;
}

int main() {
    return static_cast<int>(read(0, 1) + called(0) + stated(0));
}
