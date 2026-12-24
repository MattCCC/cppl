// SPEC: DECLCOVER-031
// Functions and variables with the names of functions the compiler knows, each
// under a symbol of its own. The name decides nothing: C++ gives a function
// without C language linkage, one of internal linkage and a member a mangled
// symbol, so each runs as it is written, at every level of optimization.

// C++ mangles the name of a function without C language linkage at the global
// scope too.
verified int ffs(int x)
    ensures (result == x)
{
    return x;
}

verified long round(long x)
    ensures (result == x)
{
    return x;
}

verified static int read(int x)
    expects (x < 100)
    ensures (result == x + 1)
{
    return x + 1;
}

namespace {

verified int isascii(int x)
    ensures (result == x)
{
    return x;
}

} // namespace

namespace bank {

using Size = decltype(sizeof 0);

unsigned bzero = 3u;

verified int access(int x)
    ensures (result == x)
{
    return x;
}

struct Cursor {
    int at;

    verified int write(int x) const
        ensures (result == x)
    {
        return x;
    }

    verified static int toascii(int x)
        ensures (result == x)
    {
        return x;
    }

    // An allocation function of a class is the class's.
    static void* operator new(Size size) {
        return ::operator new(size);
    }
    static void operator delete(void* storage) {
        ::operator delete(storage);
    }
};

struct Arena {
    alignas(16) unsigned char storage[256];
};

} // namespace bank

// An allocation function with a parameter of the program's own is an overload.
void* operator new(bank::Size, bank::Arena& arena) {
    return static_cast<void*>(arena.storage);
}

extern "C" {

// A static function has no language linkage, so its symbol is mangled here too.
// The attribute `unused` gives it no other.
[[gnu::unused]] verified static int bcmp(int x)
    ensures (result == x)
{
    return x;
}

// C language linkage, under names that no table of the compiler has.
verified int bank_ffs(int x)
    ensures (result == x)
{
    return x;
}

int Java_bank_Cursor_first__I(int x) {
    return x;
}
}

// An assembler label with a symbol that is nobody else's. Clang knows `toupper`
// by the name, but only with C language linkage.
int toupper(int x) asm("bank_toupper");
verified int toupper(int x)
    ensures (result == x)
{
    return x;
}

// The compiler calls no function of these two names where the source does not,
// so nothing of it reaches an object under one. The others have a mangled
// symbol.
int index = 1;
unsigned access = 2u;
static unsigned memset = 5u;
const unsigned memmove = 6u;

// The variable of a structured binding has no name. Its symbol is mangled from
// the names of its parts.
struct Both {
    int left;
    int right;
};
auto [stat, open] = Both{9, 10};
const auto [clock, time] = Both{11, 12};

// The base of a class declares nothing, so it has no symbol to ask for.
struct Sounding {
    int depth = 3;
};
struct Upper : virtual Sounding {
    int upper = 4;
};
struct Lower : virtual Sounding {
    int lower = 5;
};
struct Harbour : Upper, virtual Lower {
    int berths = 6;
};

int main(int argc, char**) {
    static unsigned bzero = 4u;
    static auto [fork, link] = Both{13, 14};
    if (stat + open + clock + time + fork + link != 69) {
        return 3;
    }
    Harbour harbour;
    if (harbour.depth + harbour.upper + harbour.lower + harbour.berths != 18) {
        return 4;
    }
    const int n = 7 + argc;
    const bank::Cursor cursor{n};
    bank::Cursor* const allocated = new bank::Cursor{n};
    const int at = allocated->at;
    delete allocated;
    bank::Arena arena;
    const int placed = *new (arena) int(n);
    if (ffs(n) != n || round(8L) != 8L || read(n) != n + 1 || isascii(n) != n || bank::access(n) != n ||
        cursor.write(n) != n || bank::Cursor::toascii(199) != 199 || bcmp(n) != n || bank_ffs(n) != n ||
        Java_bank_Cursor_first__I(n) != n || toupper(n) != n || at != n || placed != n) {
        return 1;
    }
    return index == 1 && access == 2u && bank::bzero == 3u && bzero == 4u && memset == 5u && memmove == 6u ? 0 : 2;
}
