// SPEC: DECLCOVER-031
// Second names of definitions, for a target whose object files have them.
extern "C" {

verified unsigned kept(unsigned x)
    ensures (result == x)
{
    return x;
}

void cleared(void*, unsigned long) {}
void bzero(void*, unsigned long) __attribute__((alias("cleared")));

using Clear = void(void*, unsigned long);
Clear* chosen() {
    return cleared;
}
void bcopy(void*, unsigned long) __attribute__((ifunc("chosen")));

unsigned data = 5u;
extern unsigned memset __attribute__((alias("data")));

// An alias under a name that is nobody else's.
unsigned kept_as(unsigned x) __attribute__((alias("kept")));
}
