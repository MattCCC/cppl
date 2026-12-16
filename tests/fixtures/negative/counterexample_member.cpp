// SPEC: CEX-001
// The two bounds admit exactly one pair the claim fails at: low 3, high 4. The
// twin whose bound is 3 is highest_is_not_above in
// fixtures/counterexample_names.cpp.

struct Limits {
    unsigned int low;
    unsigned int high;
};

law highest_is_not_above(Limits l)
    expects (l.low == 3u && l.high <= 4u)
    proves (l.high <= l.low);

int main() {
    const Limits limits{3u, 3u};
    return limits.high <= limits.low ? 0 : 1;
}
