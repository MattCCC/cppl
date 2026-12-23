// A definition over a quotient states an independence claim as a lift does. Another definition has
// the name of that claim (SPEC.md SCHEMA-018, SCHEMA-040, SCHEMA-087).
// Accepted twin: the unit `beside` of e2e/typed_quotients.sh.

@quotient Difference(@Sigma(@Z n){@Z} p, @Sigma(@Z n){@Z} q) = fst(p) + snd(q) == fst(q) + snd(p);
@def twice(Difference p) : Difference = pair(fst(p) + fst(p), snd(p) + snd(p));
@def twiceIndependent(@Z x) : @Z = x + x;

law doubled(Difference a) proves (twice(a) == twice(a));

law natural(@Z x) proves (twiceIndependent(x) == x + x);

int main() {
    return 0;
}
