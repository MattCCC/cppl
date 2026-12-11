// SPEC: CXXTYPE-014
// The core holds integers of magnitude at most 2^127 - 1. A proof whose
// normal form needs a coefficient past it is refused, never wrapped, even
// where the claim is true.
law past_the_bound()
    proves (forall (@Z z) { z * 9223372036854775807 * 9223372036854775807 * 4 == z * 9223372036854775807 * 9223372036854775807 * 4 });

int main() {
    return 0;
}
