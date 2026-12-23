// C++23: a function may take another branch where the program runs it.
constexpr int hint(int x) {
    if consteval {
        return 1;
    } else {
        return 2147483647 + x;
    }
}

verified long asked(int x)
    ensures (result == x)
{
    return __builtin_expect(x, hint(1));
}

int main() {
    return static_cast<int>(asked(0));
}
