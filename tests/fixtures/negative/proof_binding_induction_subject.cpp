// A premise about the subject of an induction is not in scope in its arms, so nothing is
// inferred from it there (SPEC.md PROOF-018, INDUCT-005). Accepted twin: fixtures/proof_bindings.cpp.

pure unsigned add(unsigned x, unsigned y) {
    return x + y;
}

proof small_sum(unsigned n)
    proves (n < 11u ==> add(n, 0u) < 11u)
{
    assume small : n < 11u;
    induction n {
        zero => {
            let below = small;
            refl;
        }

        successor(pred) => {
            assume below : pred + 1u < 11u;
            refl;
        }
    }
}

int main() {
    return 0;
}
