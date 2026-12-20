// SPEC: FFI-001, FFI-002, VERIFIED-042, EDGECASE-095
#include <unistd.h>

verified unsigned unchecked_byte(int descriptor)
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
    return byte;
}
