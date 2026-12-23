// The expectation of negative/builtin_expect/if_consteval.cpp, computed as a
// constant alone and named in the call.
constexpr int hint(int x) {
    if consteval {
        return 1;
    } else {
        return 2147483647 + x;
    }
}

constexpr int kAsked = hint(1);

verified long asked(int x)
    ensures (result == x)
{
    return __builtin_expect(x, kAsked);
}

int main() {
    return static_cast<int>(asked(0));
}
