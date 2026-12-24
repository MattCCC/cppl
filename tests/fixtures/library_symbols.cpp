// SPEC: DECLCOVER-031, STDOBL-043
// Functions of the C library, which the program declares again and does not
// define. Each is the library's own: what a contract says of `abs` is what its
// model states, and an unsafe block calls `puts`.
#include <cstdlib>

extern "C" int abs(int);
extern "C" int puts(const char*);

verified int magnitude(int x)
    expects (x > -100 && x < 100)
    ensures (result == x || result == -x)
{
    return abs(x);
}

verified unsigned greeted(unsigned x)
    ensures (result == x)
{
    unsafe {
        puts("greeted");
    }
    return x;
}

int main(int argc, char**) {
    return magnitude(-7 * argc) == 7 * argc && greeted(5u) == 5u ? 0 : 1;
}
