// The expectations of negative/builtin_expect/unfollowed_construct.cpp with a
// value where the function threw and one where the operand was left out.
constexpr int checked(int x) {
    return x > 0 ? x : 0;
}

verified long thrown(int x)
    ensures (result == x)
{
    return __builtin_expect(x, checked(1));
}

verified long omitted(int x)
    ensures (result == x)
{
    return __builtin_expect(x, 1 ? 1 : 2);
}

int main() {
    return static_cast<int>(thrown(0) + omitted(0));
}
