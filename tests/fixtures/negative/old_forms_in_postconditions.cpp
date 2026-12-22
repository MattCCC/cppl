// SPEC: WORD-001, WORD-007
// Every place a postcondition can write `old(...)` is the entry-value form,
// with a function named `old` in scope: after an implication, as an argument,
// under a quantifier, beside a conjunction, spaced from its parenthesis, and
// written by a macro, which is expanded before the form is read (SPEC.md 3.2).
// Each claim below holds only if the form were a call of that function, which
// adds one; as the entry value of `x`, which each function returns, every one
// is false and refused where it is stated.
pure unsigned old(unsigned v) {
    return v + 1u;
}
pure unsigned keep(unsigned v) {
    return v;
}
#define ENTRY(e) old(e)

verified unsigned after_implication(unsigned x)
    ensures (x < 5u ==> result + 1u == old(x))
{
    return x;
}

verified unsigned as_argument(unsigned x)
    ensures (result + 1u == keep(old(x)))
{
    return x;
}

verified unsigned under_quantifier(unsigned x)
    ensures (forall (unsigned y) { y == y && result + 1u == old(x) })
{
    return x;
}

verified unsigned spaced(unsigned x)
    ensures (result == x && result + 1u == old (x))
{
    return x;
}

verified unsigned through_macro(unsigned x)
    ensures (result + 1u == ENTRY(x))
{
    return x;
}

int main() {
    return static_cast<int>(after_implication(1u) + as_argument(2u) + under_quantifier(3u) + spaced(4u) +
                            through_macro(5u));
}
