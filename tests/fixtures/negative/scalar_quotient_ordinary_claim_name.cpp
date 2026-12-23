// An ordinary Law beside the unit has the name under which the lift of a scalar quotient states its
// claim. The claims are Laws of the unit, so no other Law takes their names (SPEC.md SCHEMA-012,
// SCHEMA-040). Accepted twin: the unit `beside` of e2e/typed_quotients.sh.

@quotient Mod3(@Z x, @Z y) = euclidMod(x, @Z(3)) == euclidMod(y, @Z(3));
@lift residue(Mod3 x) : @Z = euclidMod(x, @Z(3));

law residueIndependent(@Z x) proves (x == x);

law equal(Mod3 a, Mod3 b) expects (a == b) proves (residue(a) == residue(b));

int main() {
    return 0;
}
