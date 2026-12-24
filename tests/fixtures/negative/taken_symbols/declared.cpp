// SPEC: DECLCOVER-031, TUBOUND-004
// Functions of another unit, whose contracts this one calls them by. LLVM infers
// from the symbols that the two write nothing they are handed, so the caller
// would read `state` as it was before the call, whatever their unit proved.
extern "C" {
verified int access(unsigned& state, int next)
    expects (next >= 0)
    ensures (state == 7u);
}

verified int removed(unsigned& state) asm("unlink")
    ensures (state == 9u);

verified unsigned f(unsigned& state)
    ensures (result == 7u)
{
    state = 1u;
    const int n = access(state, 0);
    return state;
}

verified unsigned g(unsigned& state)
    ensures (result == 9u)
{
    state = 1u;
    const int n = removed(state);
    return state;
}
