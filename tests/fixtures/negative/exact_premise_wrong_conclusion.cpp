// SPEC: PROOF-012
// Every premise of `step` stands here, but its conclusion is not the goal:
// establishing premises never changes what evidence concludes.
law step(unsigned x)
    expects (x < 10u)
    proves (x + 1u <= 10u);

proof other_conclusion(unsigned x)
    proves (x < 10u ==> x + 2u <= 10u)
{
    assume small : x < 10u;
    exact step(x);
}

int main() {
    return 0;
}
