// A header included as a system header (-isystem). Its inline functions are
// emitted only where emitted code refers to them, so the memory safety
// profile does not list them; a function it defines out of line is emitted by
// every unit that includes it, and is refused like any other (RFC 0031
// MSP-041).
#pragma once

inline int system_inline(int value) {
    return value + 1;
}

int system_defined(int value) {
    return value;
}
