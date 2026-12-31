// SPEC: TRUSTED-010, CLASS-004, EXCEPT-001
// What a constructor's function-try-block opens with is read as the body's
// opening is: a request for access there is a request, not C++ left to Clang.
// The constructor is refused for the pointer it takes, and for nothing in the
// request.
trusted law sink(unsigned* q)
    proves (writable(q));

verified void clear(unsigned* p)
    expects (writable(p))
{
    *p = 0u;
}

struct Resetter {
    unsigned done;

    verified explicit Resetter(unsigned* p)
        ensures (done == 1u)
    try : done(1u) {
        writable(p) by sink(p);
        clear(p);
    } catch (...) {
        throw;
    }
};

int main() {
    unsigned x = 5u;
    Resetter resetter(&x);
    return x == 0u && resetter.done == 1u ? 0 : 1;
}
