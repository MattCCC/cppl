// SPEC: PROOF-016
// The premise of `step` does not follow from what stands here: x < 20 leaves
// x + 1 <= 10 false at x = 15. Twin of `named_premise` in exact_premises.cpp.
law step(unsigned x)
    expects (x < 10u)
    proves (x + 1u <= 10u);

proof weaker_premise(unsigned x)
    proves (x < 20u ==> x + 1u <= 10u)
{
    assume small : x < 20u;
    exact step(x);
}

int main() {
    return 0;
}
