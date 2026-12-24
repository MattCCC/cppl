// SCHEMA-040. A Law beside a quotient, in its namespace, has the name of a claim
// of the quotient. In another namespace it stands (math_scopes.cpp).
namespace differences {
@quotient Difference(@Sigma(@Z n){@Z} p, @Sigma(@Z n){@Z} q) = fst(p) + snd(q) == fst(q) + snd(p);
law difference_itself(Difference a)
    proves (a == a);
law DifferenceReflexive(int x)
    proves (x == x);
}
