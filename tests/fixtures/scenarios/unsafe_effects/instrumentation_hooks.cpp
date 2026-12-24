// SPEC: UNSAFE-005
// REFUSED: has a symbol that is not the program's to give
// The hook of -finstrument-functions is not the program's to define next to
// verified code.
unsigned hooked = 0u;

extern "C" __attribute__((no_instrument_function)) void __cyg_profile_func_enter(void*, void*) {
    ++hooked;
}

verified unsigned same(unsigned x)
    ensures (result == x)
{
    return x;
}
