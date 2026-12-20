// SPEC: CONSTRUCT-104, FFI-002, INTERACT-018
verified unsigned state_after_jump()
    ensures (result == 1u)
{
    unsigned state = 0u;
    unsafe {
        asm goto("jmp %l[done]" : : : : done);
    }
    state = 1u;
done:
    return state;
}
