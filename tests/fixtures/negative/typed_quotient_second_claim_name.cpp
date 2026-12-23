// The claim of the second quotient parameter of a lift has a name of its own, and a definition of the
// unit has the same name (SPEC.md SCHEMA-018, SCHEMA-040, SCHEMA-087).
// Accepted twin: the unit `beside` of e2e/typed_quotients.sh.

@quotient Difference(@Sigma(@Z n){@Z} p, @Sigma(@Z n){@Z} q) = fst(p) + snd(q) == fst(q) + snd(p);
@lift plus(Difference p, Difference q) : Difference = pair(fst(p) + fst(q), snd(p) + snd(q));
@def plusIndependent2(@Z x) : @Z = x + x;

law commutes(Difference a, Difference b) proves (plus(a, b) == plus(b, a));

law doubled(@Z x) proves (plusIndependent2(x) == x + x);

int main() {
    return 0;
}
