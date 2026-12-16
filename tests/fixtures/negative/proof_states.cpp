// Proofs that stop short, for what `cppl explain` says of them: one whose last
// statement names evidence for another proposition, and one that leaves its
// goal open. The accepted proofs shown beside them are in
// fixtures/conditional_proof.cpp and fixtures/induction.cpp.

pure unsigned add_one(unsigned x) {
    return x + 1u;
}

law stable_means_three(unsigned x)
    expects (add_one(x) == x)
    proves (x == 3u);

proof stable_means_three_holds(unsigned x)
    proves (stable_means_three(x))
{
    assume premise : add_one(x) == x;
    exact premise;
}

law stable_means_four(unsigned x)
    expects (add_one(x) == x)
    proves (x == 4u);

proof stable_means_four_holds(unsigned x)
    proves (stable_means_four(x))
{
    assume premise : add_one(x) == x;
}

int main() {
    return static_cast<int>(add_one(0u));
}
