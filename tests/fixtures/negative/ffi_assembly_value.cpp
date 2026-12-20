// SPEC: CONSTRUCT-104, FFI-002, UNSAFE-005
verified unsigned unchanged()
    ensures (result == 0u)
{
    unsigned value = 0u;
    unsafe {
        asm volatile("incl %0" : "+r"(value) : : "cc");
    }
    return value;
}
