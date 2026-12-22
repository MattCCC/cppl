// SPEC: CXXTYPE-006, CXXTYPE-016, PROOF-008, PROOF-011, PROOF-016, PROOFSRC-005
// Written proofs over parameters whose types carry a membership no statement
// can spell. `assume` names the premise a declaration writes behind it, named
// evidence establishes the membership its arguments owe, and rewriting with an
// equality of collections rewrites everything the goal reads of the left one.
law named_premise(@Seq<int> s, @N i)
    expects (i < size(s))
    proves (i < size(s))
{
    assume inside : i < size(s);
    exact inside;
}

// The equality of two partial observations owes that both are defined, and
// `refl` closes it where the premises standing here show that.
proof same_length(@Seq<int> s)
    proves (Eq<@N>(size(s), size(s)))
{
    refl;
}

proof same_element(@Seq<int> s, @N i)
    proves (i < size(s) ==> Eq<int>(at(s, i), at(s, i)))
{
    assume inside : i < size(s);
    refl;
}

proof same_quotient(unsigned x, unsigned d)
    proves (d != 0u ==> Eq<unsigned>(x / d, x / d))
{
    assume nonzero : d != 0u;
    refl;
}

// Evidence over fewer parameters than the goal, and evidence whose remaining
// premise is the statement after it.
proof length_beside_an_index(@Seq<int> s, @N i)
    proves (Eq<@N>(size(s), size(s)))
{
    exact same_length(s);
}

proof element_beside_a_bound(@Seq<int> s, @N i, @N n)
    proves (i < size(s) ==> Eq<int>(at(s, i), at(s, i)))
{
    assume inside : i < size(s);
    apply same_element(s, i);
    exact inside;
}

proof element_after_a_fact(@Seq<int> s, @N i)
    proves (i < size(s) ==> Eq<int>(at(s, i), at(s, i)))
{
    let length : Eq<@N>(size(s), size(s)) = same_length(s);
    assume inside : i < size(s);
    refl;
}

// A statement may name one range premise of several.
type Small = unsigned where (self < 10u);

proof second_is_small(Small a, Small b)
    proves (b < 10u)
{
    assume small : b < 10u;
    exact small;
}

proof equal_sequences_agree(@Seq<int> s, @Seq<int> t, @N i)
    proves (Eq<@Seq<int>>(s, t) ==> (i < size(s) ==> Eq<int>(at(s, i), at(t, i))))
{
    assume same : Eq<@Seq<int>>(s, t);
    assume inside : i < size(s);
    rewrite same;
    refl;
}

proof equal_sets_agree(@Set<@Z> s, @Set<@Z> t, @Z k)
    proves (Eq<@Set<@Z>>(s, t) ==> (Eq<bool>(contains(t, k), true) ==> contains(s, k)))
{
    assume same : Eq<@Set<@Z>>(s, t);
    assume held : Eq<bool>(contains(t, k), true);
    rewrite same;
    exact held;
}

proof equal_maps_agree(@Map<@Z, int> m, @Map<@Z, int> n, @Z k)
    proves (Eq<@Map<@Z, int>>(m, n) ==> ((contains(m, k) && contains(n, k)) ==> Eq<int>(at(m, k), at(n, k))))
{
    assume same : Eq<@Map<@Z, int>>(m, n);
    assume held : contains(m, k) && contains(n, k);
    rewrite same;
    refl;
}

int main() {
    return 0;
}
