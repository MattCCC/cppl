// The expectation of negative/builtin_expect/allocation.cpp, computed as a
// constant alone and named in the call.
constexpr int allocated(int x) {
    int* const owned = new int(x);
    const int value = *owned;
    delete owned;
    return value;
}

constexpr int kOwning = allocated(1);

verified long owning(int x)
    ensures (result == x)
{
    return __builtin_expect(x, kOwning);
}

int main() {
    return static_cast<int>(owning(0));
}
