// A return type whose template arguments hold brackets, or that is a `decltype`,
// ends before the name: each contract is that function's, and false.
constexpr int two() {
    return 2;
}

template <int N>
struct Is {
    using type = int;
};

template <bool B, class T, class U>
struct If {
    using type = T;
};

verified Is<(2)>::type parenthesized(int x)
    ensures (result == x)
{
    return 0;
}

verified Is<two()>::type called(int x)
    ensures (result == x)
{
    return 0;
}

verified Is<int{2}>::type braced(int x)
    ensures (result == x)
{
    return 0;
}

verified Is<static_cast<int>(2)>::type cast(int x)
    ensures (result == x)
{
    return 0;
}

verified If<(sizeof(int) > 2), int, long>::type compared(int x)
    ensures (result == x)
{
    return 0;
}

verified decltype(two()) declared(int x)
    ensures (result == x)
{
    return 0;
}

verified auto trailing(int x) -> Is<two()>::type
    ensures (result == x)
{
    return 0;
}

int main() {
    return parenthesized(0) + called(0) + braced(0) + cast(0) + compared(0) + declared(0) + trailing(0);
}
