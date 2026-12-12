// A false clause, and a whole verified function with a false contract, each
// written inside a macro a backslash continues over several lines. Verification
// reads the program as preprocessed, where each stands expanded where it is
// used, so each is recognized and refused there (SPEC.md VERIFIED-008,
// CASE-015). Driven by negative/continued_macro_claims.sh.

#define CLAIMED_RESULT(expected) \
    ensures (result ==           \
             (expected))

verified int one() CLAIMED_RESULT(2) {
    return 1;
}

#define TRIPLED(name)                                 \
    verified int name(int value)                      \
        expects (value >= 0 && value <= 1000)         \
        ensures (result == value * 3)                 \
    {                                                 \
        return value + value;                         \
    }

TRIPLED(doubled)

int main() {
    return one() + doubled(1) == 3 ? 0 : 1;
}
