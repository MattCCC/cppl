// SPEC: PROOF-008, PROOF-011, PROOF-016, PROOFSRC-005
// The refused counterparts of `collection_proofs.cpp`.
type Small = unsigned where (self < 10u);

// The premise the law writes stands in front of the one named.
law past_a_written_premise(@Seq<int> s, @N i)
    expects (i < size(s))
    proves (0 < size(s) ==> i < size(s))
{
    assume nonempty : 0 < size(s);
    assume inside : i < size(s);
    exact inside;
}

proof bounded(Small a)
    proves (a < 10u)
{
    assume small : a < 10u;
    exact small;
}

proof every_unsigned_is_small(unsigned n)
    proves (n < 10u)
{
    exact bounded(n);
}

proof unchecked_division(unsigned x, unsigned d)
    proves (x / d == 1u ==> x / d == 1u)
{
    assume one : x / d == 1u;
    exact one;
}

proof another_index(@Seq<int> s, @Seq<int> t, @N i, @N j)
    proves (Eq<@Seq<int>>(s, t) ==> ((i < size(s) && j < size(t)) ==> Eq<int>(at(s, i), at(t, j))))
{
    assume same : Eq<@Seq<int>>(s, t);
    assume inside : i < size(s) && j < size(t);
    rewrite same;
    refl;
}

int main() {
    return 0;
}
