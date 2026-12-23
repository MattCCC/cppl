// The expectations of negative/builtin_expect/no_definition.cpp, one with the
// function defined and one computed as a constant alone and named in the call.
int declared(int x) {
    return x;
}

constexpr long kNested = __builtin_expect(1, 2147483647 + 1);

verified long unshown(int x)
    ensures (result == x)
{
    return __builtin_expect(x, true || declared(1) > 0);
}

verified long nested(int x)
    ensures (result == x)
{
    return __builtin_expect(x, kNested);
}

int main() {
    return static_cast<int>(unshown(0) + nested(0));
}
