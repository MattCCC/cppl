// SPEC: TEMPLATE-003, DECLCOVER-027
// An explicit specialization that is not `verified`, called from a verified
// function. Its template argument has the value of that of `width<2>` and
// another type, and libclang reports the value alone, so it was taken for an
// instantiation of the verified template, checked against the contract
// instantiated for `width<2>` and counted as proven. It is an ordinary
// function that states no contract, and `negative/specialization_arguments.sh`
// refuses the call.

template <auto V>
verified unsigned long width()
    ensures (result == sizeof(V))
{
    return sizeof(V);
}

template <> unsigned long width<'\2'>() {
    return 4ul;
}

verified unsigned long narrow()
    ensures (result == 4ul)
{
    return width<'\2'>();
}

int main() {
    return static_cast<int>(width<2>() + narrow());
}
