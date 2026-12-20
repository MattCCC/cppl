// SPEC: FFI-001, FFI-002, FFI-011, CONSTRUCT-104, INTERACT-018
#include <unistd.h>

// An unchecked, synchronous POSIX call borrows one byte of local storage.
// Neither its return value nor its out parameter has a known value on exit.
extern "C" verified unsigned sample_byte(int descriptor) noexcept
    ensures (result <= 100u)
{
    unsigned char byte = 0;
    ssize_t count = 0;
    unsafe {
        count = read(descriptor, &byte, sizeof byte);
    }
    if (count != 1) {
        return 0u;
    }
    if (byte > 100u) {
        return 100u;
    }
    return byte;
}

extern "C" verified unsigned swapped(unsigned input) noexcept
    ensures (result <= 100u)
{
    unsigned value = input;
    unsafe {
        asm volatile("bswap %0" : "+r"(value) : : "memory");
    }
    if (value > 100u) {
        return 100u;
    }
    return value;
}

extern "C" verified unsigned observed(int descriptor) noexcept
    ensures (result <= 100u)
{
    return sample_byte(descriptor);
}
