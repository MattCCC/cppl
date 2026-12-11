// SPEC: CASE-018
// The refused half of a matched pair whose accepted half is `settled` in
// `fixtures/case_split.cpp`. The two differ only in the split: without it, the
// contract divides by a divisor that is not a constant, whose quotient
// arithmetic leaves unknown (KERNEL.md 12). With it, each case's result, and so
// the divisor, is a constant.
enum class Mode : unsigned { idle = 0u, busy = 1u };

verified unsigned unsplit(Mode m)
    expects (static_cast<unsigned>(m) <= 1u)
    ensures (result / (result + 1u) == 0u)
{
    return static_cast<unsigned>(m);
}

int main() {
    return 0;
}
