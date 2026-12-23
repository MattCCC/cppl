// An expectation is followed through the constructs the implementation names,
// and one that holds any other is refused by the name Clang gives that one, if
// it gives it one.
constexpr int checked(int x) {
    return x > 0 ? x : throw x;
}

verified long thrown(int x)
    ensures (result == x)
{
    return __builtin_expect(x, checked(1));
}

verified long omitted(int x)
    ensures (result == x)
{
    return __builtin_expect(x, 1 ?: 2);
}

int main() {
    return static_cast<int>(thrown(0) + omitted(0));
}
