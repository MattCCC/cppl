// SPEC: UNSAFE-003, UNSAFE-005
// A return from inside an unsafe block is one way out of it, and reaching its
// end is another: on that path control falls off the end of a function that
// returns a value, which C++ leaves undefined.
verified unsigned returns_inside(unsigned a)
    ensures (result == a)
{
    unsafe {
        return a;
    }
}

int main() {
    return static_cast<int>(returns_inside(1u));
}
