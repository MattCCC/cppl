// SPEC: CONSTRUCT-104, FFI-002, VERIFIED-043
verified bool unchanged(unsigned* p)
    expects (p != nullptr)
    ensures (result)
{
    unsafe {
        asm volatile("xor %0, %0" : "=r"(p) : : "cc");
    }
    return p != nullptr;
}
