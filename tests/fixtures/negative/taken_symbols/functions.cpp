// SPEC: DECLCOVER-031
// Functions the program defines under a symbol that is not its to give. LLVM
// takes one under the symbol of a function it knows for the library's, whatever
// the definition says, and calls some where the source calls none. Whether the
// function is verified, and whether anything calls it, makes no difference.
extern "C" {

// The lowest bit of 8 is 8 here, and 4 for the library.
verified int ffs(int x)
    ensures (result == x)
{
    return x;
}

int isdigit(int c) {
    return c - 47;
}

// Clang calls it for `= {}` on macOS.
void bzero(void*, unsigned long) {}

void __cxa_pure_virtual() {}

// A friend defined in the class has the language linkage of the block.
struct Range {
    friend int strnlen(const Range&, int most) {
        return most;
    }
};

// Marked `used`, a static function has its plain name for a second symbol.
__attribute__((used)) static void memset(void*, int, unsigned long) {}

namespace {
[[gnu::used, gnu::noinline]] void memcpy(void*, const void*, unsigned long) {}
} // namespace

__attribute__((used)) static void memmove(void*, const void*, unsigned long);
static void bcopy(const void*, void*, unsigned long);
}

// The first declaration decides that it is of the block, and any may mark it.
static void memmove(void*, const void*, unsigned long) {}
__attribute__((used)) static void bcopy(const void*, void*, unsigned long) {}

namespace bank {

// The namespace is no part of a symbol with C language linkage.
extern "C" int access(unsigned& state, int next) {
    state = 7u;
    return next;
}

} // namespace bank

// Replacements of the library's allocation functions, which `new` and `delete`
// call.
void* operator new(decltype(sizeof 0)) {
    static unsigned long long storage[4];
    return static_cast<void*>(storage);
}

void operator delete(void*) noexcept {}
