// SPEC: SCHEMA-060 SCHEMA-029 CXXTYPE-016
// Two sequences of equal sizes are equal when their reads are equal at every
// index below both sizes. No Law here names an element of the type, so each
// holds of a type that has no value.

law same_reads(@Type T, @Seq<T> s, @Seq<T> t)
    expects (n : size(s) == size(t), h : forall(@N i){i < size(s) && i < size(t) ==> s[i] == t[i]})
    proves (s == t);
// The premises and the conclusion turned, and the bounds in the other order.
law turned_reads(@Type T, @Seq<T> s, @Seq<T> t)
    expects (n : size(t) == size(s), h : forall(@N i){i < size(t) && i < size(s) ==> t[i] == s[i]})
    proves (s == t);
law crossed_bounds(@Type T, @Seq<T> s, @Seq<T> t)
    expects (n : size(s) == size(t), h : forall(@N i){i < size(t) && i < size(s) ==> s[i] == t[i]})
    proves (s == t);
// Equal sizes by way of a natural number and of a third sequence.
law counted_reads(@Type T, @N n, @Seq<T> s, @Seq<T> t)
    expects (a : size(s) == n, b : n == size(t), h : forall(@N i){i < size(s) && i < size(t) ==> s[i] == t[i]})
    proves (s == t);
law related_reads(@Type T, @Seq<T> r, @Seq<T> s, @Seq<T> t)
    expects (e : r == s, n : size(r) == size(t), h : forall(@N i){i < size(s) && i < size(t) ==> s[i] == t[i]})
    proves (s == t);
// Beside another fact about the same index, and under the premises of a goal.
law ordered_reads(@Type T, @Seq<T> s, @Seq<T> t, @N n)
    expects (h : size(s) == size(t) && (forall(@N i){i <= i && (i < size(s) && i < size(t) ==> s[i] == t[i])}))
    proves (s == t);
law every_sequence(@Type T, @Seq<T> s)
    proves (forall(@Seq<T> t){size(s) == size(t) ==>
                              (forall(@N i){i < size(s) && i < size(t) ==> s[i] == t[i]}) ==> s == t});
// Sequences of one sized type have equal sizes by their type.
law same_vector(@Type T, @N n, @Sized<T, n> s, @Sized<T, n> t)
    expects (h : forall(@N i){i < size(s) && i < size(t) ==> s[i] == t[i]})
    proves (heq(s, t));
// Two sequences without an element, over any type.
law both_empty(@Type T, @Seq<T> s, @Seq<T> t)
    expects (a : size(s) == @N(0), b : size(t) == @N(0))
    proves (s == t)
{
    let h : forall(@N i){i < size(s) && i < size(t) ==> s[i] == t[i]} = {
    }
}
// The same conclusion directly, including lengths given by the type.
law empty_sequences(@Type T, @Seq<T> s, @Seq<T> t)
    expects (a : size(s) == @N(0), b : @N(0) == size(t))
    proves (s == t);
law empty_through_index(@Type T, @Seq<T> s, @Seq<T> t, @N n)
    expects (a : size(t) == n, b : n == size(s), z : n == @N(0))
    proves (s == t);
law zero_vectors(@Type T, @Sized<T, @N(0)> s, @Sized<T, @N(0)> t)
    proves (heq(s, t));
law empty_vectors(@Type T, @N n, @Sized<T, n> s, @Sized<T, n> t)
    expects (z : n == @N(0))
    proves (heq(s, t));
// The equality as evidence of a later step, and at other terms.
law same_image(@Type T, @Type U, @Fn<@Seq<T>, U> f, @Seq<T> s, @Seq<T> t)
    expects (n : size(s) == size(t), h : forall(@N i){i < size(s) && i < size(t) ==> s[i] == t[i]})
    proves (f(s) == f(t))
{
    let e : s == t = {
    }
}
law same_values(@Type T, @Fn<@N, @Seq<T>> f, @N n, @N m)
    expects (a : size(f(n)) == size(f(m)), h : forall(@N i){i < size(f(n)) && i < size(f(m)) ==> f(n)[i] == f(m)[i]})
    proves (f(n) == f(m))
{
    exact same_reads(T, f(n), f(m));
}
// Both directions: the equality states the reads again.
law equality_is_reads(@Type T, @Seq<T> s, @Seq<T> t)
    expects (n : size(s) == size(t))
    proves (s == t <==> (forall(@N i){i < size(s) && i < size(t) ==> s[i] == t[i]}))
{
    let there : s == t ==> (forall(@N i){i < size(s) && i < size(t) ==> s[i] == t[i]}) = {
    }
    let back : (forall(@N i){i < size(s) && i < size(t) ==> s[i] == t[i]}) ==> s == t = {
    }
}
// The reads as total conditional values, with an element for the other case.
law total_reads(@Type T, @Seq<T> s, @Seq<T> t, T d)
    expects (n : size(s) == size(t),
             h : forall(@N i){branch(i < size(s), u, at(s, i, u), d) == branch(i < size(t), v, at(t, i, v), d)})
    proves (s == t);
