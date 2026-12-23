// Two functions that agree at zero or at one form no equivalence: agreement at different arguments
// does not chain. The claim has no scalar reading, so it is refused where it is stated, with the Law
// that would have to prove it (SPEC.md SCHEMA-086, SCHEMA-096). Accepted twin: the unit `extensional`
// of e2e/typed_quotients.sh.

@inductive Color { Red; Green; Blue; }
@quotient Somewhere(@Fn<@N,Color> f, @Fn<@N,Color> g) = f(@N(0)) == g(@N(0)) || f(@N(1)) == g(@N(1));

law reflexive(Somewhere a) proves (a == a);

int main() {
    return 0;
}
