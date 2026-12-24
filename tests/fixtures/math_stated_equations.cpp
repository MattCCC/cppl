// SPEC: SCHEMA-029 SCHEMA-073 SCHEMA-074
// An equation of function values, of sizes, of reads or of chosen values that
// a premise states under a condition proves itself once the condition holds.
// Equal arguments are enough for such an equation and not necessary.
@structure Pointed(@Type T) {
    @Fn<T, T> step;
    T start;
};
@inductive Count {
    None;
    More(Count);
}

law follows(@Type T, @Fn<T, T> f, @Prop P, T a, T b)
    expects (p : P, d : P ==> f(b) == f(a))
    proves (f(b) == f(a));
law turned(@Type T, @Fn<T, T> f, @Prop P, T a, T b)
    expects (p : P, d : P ==> f(b) == f(a))
    proves (f(a) == f(b));
law in_a_case(@Type T, @Fn<T, T> f, T a, T b, T c)
    expects (d : f(b) == f(a) || f(c) == f(a))
    proves (f(c) == f(a) || f(b) == f(a));
law from_either(@Type T, @Fn<T, T> f, @Prop P, T a, T b)
    expects (d : (P ==> f(b) == f(a)) && (!P ==> f(a) == f(b)), e : P || !P)
    proves (f(b) == f(a));
law equivalent(@Type T, @Prop P, @Fn<T, T> f, T a, T b)
    expects (d : P <==> f(b) == f(a))
    proves (P <==> f(b) == f(a));
// The antecedent of the goal states the equation, for its conclusion alone.
law antecedent(@Type T, @Prop P, @Fn<T, T> f, T a, T b)
    proves ((P ==> f(b) == f(a)) ==> P ==> f(b) == f(a));
law reflexive(@Type T, @Fn<T, T> f, T a, T b)
    proves (f(b) == f(a) <==> f(a) == f(b));
// Below another function, and for the field of a dictionary.
law below(@Type T, @Fn<T, T> f, @Fn<T, T> g, @Prop P, T a, T b)
    expects (p : P, d : P ==> f(b) == f(a))
    proves (g(f(b)) == g(f(a)));
law of_a_field(@Type T, @Instance<Pointed<T>> s, @Prop P, T a)
    expects (p : P, d : P ==> s.step(a) == s.step(s.start))
    proves (s.step(a) == s.step(s.start));
law of_two_arguments(@Type T, @Fn<T, T, T> f, @Prop P, T a, T b)
    expects (p : P, d : P ==> f(a, b) == f(b, a))
    proves (f(b, a) == f(a, b));
// Sizes, reads and conditional values.
law of_sizes(@Type T, @Prop P, @Seq<T> s, @Seq<T> t)
    expects (p : P, d : P ==> size(s) == size(t))
    proves (size(t) == size(s));
law of_reads(@Type T, @Prop P, @Seq<T> s, @N i, @N j)
    expects (u : i < size(s), v : j < size(s), p : P, d : P ==> at(s, i, u) == at(s, j, v))
    proves (at(s, i, u) == at(s, j, v));
law of_choices(@Type T, @Prop P, bool c, T x, T y, T z)
    expects (p : P, d : P ==> (holds(c) ? x : y) == z)
    proves ((holds(c) ? x : y) == z);
// The equation of the values of two finite indices, of two terms with one
// constructor and of a lifted value is the equation of the indices or terms.
law of_indices(@Type T, @Prop P, @N m, @N n, @Fn<@Fin<n>, @Fin<m>> f, @Fn<@Fin<m>, T> g, @Fin<n> i, @Fin<n> j)
    expects (p : P, d : P ==> value(f(i)) == value(f(j)))
    proves (value(f(j)) == value(f(i)) && g(f(i)) == g(f(j)));
law of_constructors(@Fn<Count, Count> f, @Prop P, Count a, Count b)
    expects (p : P, d : P ==> More(f(b)) == More(f(a)))
    proves (f(b) == f(a));
law of_lifted_values(@Type T, @Fn<T, T> f, @Prop P, T a, T b, T c)
    expects (p : P, d : P ==> down(up(f(b), 0, 1), 0, 1) == f(a) && f(c) == down(up(f(b), 0, 1), 0, 1))
    proves (f(b) == f(a) && f(c) == f(b));
// The type of a variable states its equation like a premise.
law of_a_subtype(@Type T, @Prop P, @Fn<T, T> f, T a, @Subtype(T x){P ==> f(x) == f(a)} b)
    expects (p : P)
    proves (f(value(b)) == f(a));
// Equal arguments prove the equation as before, beside a premise that states it.
law by_arguments(@Type T, @Fn<T, T> f, @Prop P, T a, T b)
    expects (e : a == b, d : P ==> f(b) == f(a))
    proves (f(b) == f(a));

// A fact that is the goal closes it, whatever the automation makes of it.
law cited(@Type T, @Fn<T, T> f, T a, T b, T c)
    expects (d : f(b) == f(a) || f(c) == f(a))
    proves (f(b) == f(a) || f(c) == f(a))
{
    exact d;
}
law cited_for_all(@Type T, @Fn<T, T> f, @Fn<T, @Prop> P, T b)
    expects (d : forall(T x){P(x) ==> f(x) == f(b)})
    proves (forall(T x){P(x) ==> f(x) == f(b)})
{
    exact d;
}
law cited_product(@N a, @N b, @N c)
    expects (d : forall(@N x){a * x * b == c * x ==> x * a == b * c * x})
    proves (forall(@N x){a * x * b == c * x ==> x * a == b * c * x})
{
    exact d;
}
// The automation opens no existential fact below a quantifier.
law cited_witness(@N a)
    expects (d : forall(@N x){exists(@N y){x <= y * a}})
    proves (forall(@N x){exists(@N y){x <= y * a}})
{
    exact d;
}
law bound_again(@Type T, @Fn<T, T> f, @Fn<T, @Prop> P, T a, T b)
    expects (p : P(a), d : forall(T x){P(x) ==> f(x) == f(b)})
    proves (f(a) == f(b))
{
    let again : forall(T x){P(x) ==> f(x) == f(b)} = d;
    exact again(a);
}
