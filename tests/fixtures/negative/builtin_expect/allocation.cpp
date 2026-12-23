// C++20: a constant expression may allocate, which can fail where the program
// runs it.
constexpr int allocated(int x) {
    int* const owned = new int(x);
    const int value = *owned;
    delete owned;
    return value;
}

verified long owning(int x)
    ensures (result == x)
{
    return __builtin_expect(x, allocated(1));
}

int main() {
    return static_cast<int>(owning(0));
}
