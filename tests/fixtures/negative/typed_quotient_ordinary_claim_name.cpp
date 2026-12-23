// An ordinary Law beside the unit has the name under which the lift states the claim of its second
// parameter. The claims are Laws of the unit, so no other Law takes their names (SPEC.md SCHEMA-040,
// SCHEMA-087). Accepted twin: the unit `beside` of e2e/typed_quotients.sh.

@quotient Difference(@Sigma(@Z n){@Z} p, @Sigma(@Z n){@Z} q) = fst(p) + snd(q) == fst(q) + snd(p);
@lift plus(Difference p, Difference q) : Difference = pair(fst(p) + fst(q), snd(p) + snd(q));

law plusIndependent2(@Z x) proves (x == x);

law commutes(Difference a, Difference b) proves (plus(a, b) == plus(b, a));

int main() {
    return 0;
}
