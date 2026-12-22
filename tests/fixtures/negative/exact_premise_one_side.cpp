// SPEC: PROOF-016, PROOFSRC-004
// What stands here establishes the premise of `step` on one side of a
// disjunction only: at x = 50 it is false. A disjunction never establishes
// one of its sides alone. Twin of `named_premise` in exact_premises.cpp.
law step(unsigned x)
    expects (x < 10u)
    proves (x + 1u <= 10u);

proof one_side(unsigned x)
    proves (x < 10u || x == 50u ==> x + 1u <= 10u)
{
    assume either : x < 10u || x == 50u;
    exact step(x);
}

int main() {
    return 0;
}
