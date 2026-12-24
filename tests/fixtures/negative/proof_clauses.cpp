// A proof concludes once and has no clause but that conclusion, and a Law has
// premises and a conclusion: each other clause is refused where it stands.
proof concluding_twice(unsigned x)
    proves (x == x)
    proves (x + 0u == x)
{
    refl;
}

proof with_a_measure(unsigned x)
    proves (x == x)
    decreases (x)
{
    refl;
}

proof with_an_invariant(unsigned x)
    invariant (x < 10u)
    proves (x == x)
{
    refl;
}

proof with_a_postcondition(unsigned x)
    proves (x == x)
    ensures (x == x)
{
    refl;
}

law with_a_range(unsigned x)
    invariant (x < 10u)
    proves (x == x);

int main() {
    return 0;
}
