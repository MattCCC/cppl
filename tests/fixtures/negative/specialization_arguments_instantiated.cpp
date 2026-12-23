// SPEC: TEMPLATE-003, DECLCOVER-027
// An explicit specialization that is not `verified`, named by no expression of
// the program: only the body instantiated for `through<char>` calls it. It
// was found there as a specialization of the verified template, checked
// against the contract instantiated for `width<2>` and counted as proven,
// while `sizeof(V)` is 1 for it and it returns 4. It is an ordinary function
// that states no contract, and `negative/specialization_arguments.sh` refuses
// the call.

template <auto V>
verified unsigned long width()
    ensures (result == sizeof(V))
{
    return sizeof(V);
}

template <> unsigned long width<'\2'>() {
    return 4ul;
}

template <class T>
verified unsigned long through()
    ensures (result == 4ul)
{
    return width<static_cast<T>(2)>();
}

int main() {
    return static_cast<int>(width<2>() + through<char>());
}
