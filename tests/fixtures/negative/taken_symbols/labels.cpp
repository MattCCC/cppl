// SPEC: DECLCOVER-031
// Functions whose symbol an assembler label or a pragma states. The label says
// whose the function is, and not the name; Clang alone also knows a function of
// C linkage by its name, whatever the label.
#define TEXT_OF(tokens) #tokens
#define TEXT(tokens) TEXT_OF(tokens)

int lowest(int x) asm("ffs");
verified int lowest(int x)
    ensures (result == x)
{
    return x;
}

// The mark that keeps the prefix of the target away is no part of the symbol.
int checked(int x) asm("\01access");
int checked(int x) {
    return x;
}

struct Cursor {
    int unlinked(int x) asm("unlink") {
        return x;
    }
};

template <class T>
T first(T x) asm("strnlen");
template <class T>
T first(T x) {
    return x;
}

// The label may stand on a declaration that another scope hides.
int calls_hidden(int x) {
    extern int hidden(int x) asm("toascii");
    return hidden(x);
}
int hidden(int x) {
    return x;
}

#pragma redefine_extname renamed isascii
extern "C" int renamed(int x);
extern "C" int renamed(int x) {
    return x;
}

// Another symbol does not hide the name from Clang.
extern "C" double round(double x) asm("bank_round");
extern "C" double round(double x) {
    return x;
}

// What C++ gives `scaled(int)`: a call of that function, from any unit, would
// reach this one.
int bank_scaled(int x) asm(TEXT(__USER_LABEL_PREFIX__) "_Z6scaledi");
int bank_scaled(int x) {
    return x;
}

// Each declaration of a static function has the label, and one is named.
static int compared(int x) asm("strncmp");
static int compared(int x) {
    return x;
}
int calls_compared(int x) {
    return compared(x);
}
