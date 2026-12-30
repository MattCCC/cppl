// SPEC: UNSAFE-005
// A `const` reference bound to a local keeps nothing from a block that casts
// the `const` away: the local is written through it, and what it held before
// the block is not known to be what it holds after.

verified int cast_away()
    ensures (result == 1)
{
    int x = 1;
    const int& r = x;
    unsafe {
        const_cast<int&>(r) = 2;
    }
    return x;
}

int main() {
    return cast_away() == 2 ? 0 : 1;
}
