// SPEC: CONSTRUCT-104, INTERACT-018
verified unsigned opaque_control()
    ensures (result == 1u)
{
    unsafe {
        __asm { nop }
    }
    return 1u;
}
