// SPEC: REFINE-003, FORALL-001, CASE-011, CASE-016
// Every named equality below is guarded by a refinement membership.
// A consumer must first prove that membership using its own current scope.
type SmallEvidence = unsigned where (self < 10u);

pure unsigned identity(unsigned x) {
    return x;
}

proof member_identity(SmallEvidence x)
    proves (Eq<unsigned>(identity(x), x))
{
    assume member : x < 10u;
    refl;
}

// Membership follows by arithmetic, not by an identical hypothesis.
proof rewrite_member(unsigned x)
    proves (x < 9u ==> Eq<unsigned>(identity(x), x))
{
    assume bound : x < 9u;
    rewrite member_identity(x);
    refl;
}

proof contradictory_member(unsigned x)
    proves (x < 9u ==> (identity(x) != x ==> 1u == 2u))
{
    assume bound : x < 9u;
    assume impossible : identity(x) != x;
    contradiction member_identity(x);
}

// A runtime claim receives exactly the path's premises, not every law in
// the unit. It owes the same application premises as a written proof.
verified unsigned keep_member(unsigned x)
    expects (x < 9u)
    ensures (result == x)
{
    if (identity(x) != x) {
        contradiction member_identity(x);
    }
    return x;
}

// The value of the argument does not occur in the conclusion, but it is
// still a source expression whose division must be defined.
proof constant_claim(unsigned x)
    proves (1u == 1u)
{
    refl;
}
proof guarded_argument(unsigned x, unsigned d)
    proves (d != 0u ==> 1u == 1u)
{
    assume nonzero : d != 0u;
    exact constant_claim(x / d);
}

proof let_member(unsigned x)
    proves (x < 9u ==> identity(x) == x)
{
    assume bound : x < 9u;
    let h : Eq<unsigned>(identity(x), x) = member_identity(x);
    exact h;
}

int main() {
    return keep_member(4u) == 4u ? 0 : 1;
}
