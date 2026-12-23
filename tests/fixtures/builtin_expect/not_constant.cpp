// The expectations of negative/builtin_expect/not_constant.cpp reading a
// constant and calling a constant function.
constexpr int next(int x) {
    return x + 1;
}

verified long read(int x)
    ensures (result == x)
{
    const int copied = 1;
    return __builtin_expect(x, copied);
}

verified long called(int x)
    ensures (result == x)
{
    return __builtin_expect(x, next(0));
}

verified long stated(int x)
    ensures (__builtin_expect(result == x, 1 * 0))
{
    return x;
}

int main() {
    return static_cast<int>(read(0) + called(0) + stated(0));
}
