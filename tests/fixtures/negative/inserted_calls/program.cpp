// SPEC: UNSAFE-005
// Nothing between the two reads of `x` calls anything but `same`, so its value
// does not change. Compiled with an option that has every function call a hook,
// `same` calls the one of `hooks.cpp`, which changes it.
extern unsigned entered;

verified unsigned same(unsigned x)
    ensures (result == x)
{
    return x;
}

verified unsigned change(const unsigned& x)
    ensures (result == 0u)
{
    const unsigned before = x;
    const unsigned other = same(1u);
    return (x - before) + (other - 1u);
}

int main() {
    return static_cast<int>(change(entered));
}
