// A member function declared `noreturn`, and a function declared so only
// after its definition: returning from one is undefined ([dcl.attr.noreturn])
// wherever a declaration before the call says so, while the resource program
// follows every function and call as returning. The member function is not
// covered and neither call is; the member and the functions that are not
// declared so before they are called are (SPEC.md MEM-052, MEM-058).
verified unsigned kept(unsigned value)
    ensures (result == value)
{
    return value;
}

struct Latch {
    unsigned v;
    [[noreturn]] void trip();
    unsigned read() const {
        return v;
    }
};

void Latch::trip() {}

unsigned trips(unsigned x) {
    Latch latch{x};
    latch.trip();
    return x;
}

unsigned reads(unsigned x) {
    Latch latch{x};
    return latch.read();
}

void ends(unsigned x) {}

__attribute__((noreturn)) void ends(unsigned x);

unsigned calls_ends(unsigned x) {
    ends(x);
    return x;
}
