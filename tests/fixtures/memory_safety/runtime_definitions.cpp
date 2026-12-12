// Each kind of runtime-bearing definition the memory safety profile cannot yet
// check, each refused by name (RFC 0031 MSP-002, MSP-003). Outside the profile
// this is ordinary C++ and compiles as it always has (MSP-004).
#include <string>

int scale(int value) {
    return value * 2;
}

static int unused_helper() {
    return 1;
}

int started = scale(3);
int (*chosen)(int) = scale;
auto doubler = [](int value) {
    return value * 2;
};
std::string label = "reading";

struct Closer {
    ~Closer() {}
};
Closer closer;

template <class T> T twice(T value) {
    return value + value;
}
template int twice<int>(int);

asm("# a marker");

struct Counter {
    int value;
    Counter() : value(1) {}
};
Counter counter;

template <class T> T made = T(scale(1));
template <> long made<long> = 2;
template <> short made<short> = static_cast<short>(scale(3));
template <class T> constexpr bool is_pointer_like = false;
template <class T> constexpr bool is_pointer_like<T*> = true;
constexpr bool int_pointer_is = is_pointer_like<int*>;
int made_int = made<int> + 0;
