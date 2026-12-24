// SPEC: DECLCOVER-031, MEM-058
// A unit without C++L, under the strict memory profile. Its definitions are the
// ones that other units, and the code the compiler makes, reach by the symbol.
extern "C" int ffs(int x) {
    return x;
}

int lowest(int x) asm("isascii");
int lowest(int x) {
    return x;
}

unsigned bzero = 5u;

unsigned counted() {
    static unsigned count asm("memset") = 0u;
    return ++count;
}
