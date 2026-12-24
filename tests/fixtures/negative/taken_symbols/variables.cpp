// SPEC: DECLCOVER-031, MEM-036
// Variables under the symbol of a function the compiler calls itself. A call
// the source does not show then runs the bytes of the variable.
verified unsigned leaf(unsigned value)
    ensures (result == value)
{
    return value;
}

// A variable of the global scope has its name for its symbol. Clang calls
// `bzero` for `= {}` on macOS.
unsigned bzero = 5u;

// A name of the C library is not free for a variable either.
unsigned round = 6u;

// The symbol of `operator new(unsigned long)`, which is written with the prefix
// of the target.
unsigned _Znwm = 7u;
unsigned given asm("_ZdlPv") = 8u;

namespace bank {
extern "C" {
unsigned memcmp = 9u;
__attribute__((used)) static unsigned memmove = 10u;
}
} // namespace bank

struct Table {
    static unsigned cells asm("memcpy");
};
unsigned Table::cells = 11u;

unsigned counted() {
    static unsigned count asm("memset") = 0u;
    return ++count;
}

template <class T>
unsigned kept asm("free") = 12u;
unsigned instantiated = kept<int>;

auto closure = [](unsigned x) {
    static unsigned last asm("malloc") = 0u;
    last = x;
    return last;
};
