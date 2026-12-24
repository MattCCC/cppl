// SCHEMA-097. Claims that the automation proves over a selection of their
// facts: the facts that the scalar representation states, a universally
// quantified fact as it stands or by its instances at the variables in scope.
// Every Law here is proven and none is assumed.

// Arithmetic beside a quantified fact about an abstract predicate.
law beside_predicate(@Fn<@N, @Prop> P, @N i, @N k)
    expects (a : forall(@N j){j < k ==> P(j)}, b : i < k + @N(1))
    proves (i < k || i == k);

// Beside an implication to an abstract proposition, and from one.
law beside_conclusion(@Fn<@N, @Prop> P, @N i, @N k)
    expects (a : i < k ==> P(i), b : i < k + @N(1))
    proves (i < k || i == k);

law beside_antecedent(@Fn<@N, @Prop> P, @N i, @N k)
    expects (a : P(i) ==> i < k, b : i < k + @N(1))
    proves (i < k || i == k);

// A negated and an existential goal beside the same fact.
law not_above(@Fn<@N, @Prop> P, @N i, @N k)
    expects (a : forall(@N j){j < k ==> P(j)}, b : i < k)
    proves (!(k < i));

law witness(@Fn<@N, @Prop> P, @N k)
    expects (a : forall(@N j){j < k ==> P(j)})
    proves (exists(@N m){k < m});

// The binders and the antecedents of the goal are introduced first.
law every_bound(@Fn<@N, @Prop> P, @N k)
    expects (a : forall(@N j){j < k ==> P(j)})
    proves (forall(@N i){i < k + @N(1) ==> i < k || i == k});

// The claim over the selection is used at every binder, a type among them.
law beside_any(@Type T, @Fn<T, @Prop> P, @Fn<T, @N> f, T x, @N k)
    expects (a : forall(T y){f(y) < k ==> P(y)}, b : f(x) < k + @N(1))
    proves (f(x) < k || f(x) == k);

// The scalar step is written, and the quantified fact is then used at it.
law through_step(@Fn<@N, @Prop> P, @N i, @N k)
    expects (a : forall(@N j){j < k ==> P(j)}, b : i + @N(1) < k)
    proves (P(i))
{
    let c : i < k = {
    }
    exact a(i);
}

// So is the premise that an applied Law owes.
law either(@N i, @N k)
    expects (b : i < k + @N(1))
    proves (i < k || i == k);

law owed_first(@Fn<@N, @Prop> P, @N i, @N k)
    expects (a : forall(@N j){j < k ==> P(j)}, b : i + @N(1) < k + @N(2))
    proves (i < k || i == k)
{
    let c : i < k + @N(1) = {
    }
    exact either(i, k);
}

// A quantified fact that the representation states is selected as it stands:
// the claim needs `mono` at the calls `f(a)` and `f(b)`, and `pos` at `g(k)`.
law twice_ordered(@Fn<@N, @N> f, @Fn<@N, @Prop> P, @N a, @N b)
    expects (mono : forall(@N x, @N y){x <= y ==> f(x) <= f(y)}, c : forall(@N j){j < a ==> P(j)}, h : a <= b)
    proves (f(f(a)) <= f(f(b)) + @N(1));

law positive(@Fn<@Z, @Z> g, @Fn<@Z, @Prop> P, @Z k)
    expects (pos : forall(@Z x){@Z(0) < g(x)}, c : forall(@Z j){j < k ==> P(j)})
    proves (@Z(0) < g(@Z(0)) + g(g(k)));

// A recurrence has no scalar reading beside these calls and is taken at the
// variable in scope and at zero.
law two_steps(@Fn<@Z, @Z> g, @Z a)
    expects (st : forall(@Z x){g(x + @Z(1)) == g(x) + @Z(2)})
    proves (g(a + @Z(1)) + g(@Z(1)) == g(a) + g(@Z(0)) + @Z(4));

// A read names the fact that states its bound, in the selection too, and a
// fact that stands before that one is selected all the same.
law stored(@Fn<@N, @Prop> P, @Seq<@Z> s, @N i, @N k)
    expects (h : i < size(s), a : forall(@N j){j < size(s) ==> @Z(0) <= s[j]}, c : forall(@N j){j < k ==> P(j)})
    proves (@Z(0) <= s[i] + @Z(1));

law stored_later(@Fn<@N, @Prop> P, @Seq<@Z> s, @N i, @Z d)
    expects (b : @Z(0) <= d, h : i < size(s), a : forall(@N j){j < size(s) ==> @Z(0) <= s[j]},
             c : forall(@N j){j < i ==> P(j)})
    proves (@Z(0) <= s[i] + d);

// An antecedent of the goal that guards a read is the fact that the read
// names once it is introduced, also under a binder of the goal.
law guarded(@Fn<@N, @Prop> P, @Seq<@Z> s, @N i, @Z d)
    expects (b : @Z(0) <= d, a : forall(@N j){j < size(s) ==> @Z(0) <= s[j]}, c : forall(@N j){j < i ==> P(j)})
    proves (i < size(s) ==> @Z(0) <= s[i] + d);

law guarded_all(@Fn<@N, @Prop> P, @Map<@N, @Z> m, @N k, @Z d)
    expects (b : @Z(0) <= d, a : forall(@N j){contains(m, j) ==> @Z(0) <= m[j]}, c : forall(@N j){j < k ==> P(j)})
    proves (forall(@N i){contains(m, i) ==> @Z(0) <= m[i] + d});

// An induction whose step needs the recurrence at the predecessor. The
// recurrence has no scalar reading beside the calls of the step and is taken
// at the variables in scope: the short form, both arms left to the
// automation, the hypothesis named, and every step written as a rewrite.
law doubled(@Fn<@N, @N> s, @N n)
    expects (z : s(@N(0)) == @N(0), st : forall(@N k){s(k + @N(1)) == s(k) + @N(2)})
    proves (s(n) == @N(2) * n)
{
    induction n;
}

law doubled_arms(@Fn<@N, @N> s, @N n)
    expects (z : s(@N(0)) == @N(0), st : forall(@N k){s(k + @N(1)) == s(k) + @N(2)})
    proves (s(n) == @N(2) * n)
{
    induction n {
        zero => {
        }

        successor(k) => {
        }
    }
}

law doubled_hypothesis(@Fn<@N, @N> s, @N n)
    expects (z : s(@N(0)) == @N(0), st : forall(@N k){s(k + @N(1)) == s(k) + @N(2)})
    proves (s(n) == @N(2) * n)
{
    induction n {
        zero => {
        }

        successor(k) => {
            assume ih : s(k) == @N(2) * k;
        }
    }
}

law doubled_rewritten(@Fn<@N, @N> s, @N n)
    expects (z : s(@N(0)) == @N(0), st : forall(@N k){s(k + @N(1)) == s(k) + @N(2)})
    proves (s(n) == @N(2) * n)
{
    induction n {
        zero => {
            rewrite z;
        }

        successor(k) => {
            assume ih : s(k) == @N(2) * k;
            rewrite st(k);
            rewrite ih;
        }
    }
}

law grows(@Fn<@N, @N> f, @N n)
    expects (st : forall(@N k){f(k) < f(k + @N(1))})
    proves (f(@N(0)) <= f(n))
{
    induction n;
}

law squares(@Fn<@N, @N> s, @N n)
    expects (z : s(@N(0)) == @N(0), st : forall(@N q){s(q + @N(1)) == s(q) + @N(2) * q + @N(1)})
    proves (s(n) == n * n)
{
    induction n;
}

// Two recurrences, and a recurrence over two binders: an instance takes a
// variable for each binder.
law summed(@Fn<@N, @N> s, @Fn<@N, @N> t, @N n)
    expects (zs : s(@N(0)) == @N(0), zt : t(@N(0)) == @N(0), st : forall(@N q){s(q + @N(1)) == s(q) + @N(2)},
             tt : forall(@N q){t(q + @N(1)) == t(q) + @N(3)})
    proves (s(n) + t(n) == @N(5) * n)
{
    induction n;
}

law offset(@Fn<@N, @N, @N> g, @N m, @N n)
    expects (z : forall(@N r){g(@N(0), r) == r}, st : forall(@N q, @N r){g(q + @N(1), r) == g(q, r) + @N(2)})
    proves (g(n, m) == m + @N(2) * n)
{
    induction n;
}

// The cases of an inductive parameter, and a match read as one value, beside
// the quantified fact.
@inductive Count {
    Zero;
    Succ(Count);
}

law cases_beside(@Fn<@N, @Prop> P, Count c, @N i, @N k)
    expects (a : forall(@N j){j < k ==> P(j)}, b : i < k + @N(1))
    proves (match(c){Zero => i, Succ(p) => i} < k + @N(2));

law opaque_beside(@Fn<@N, @Prop> P, Count c, @N k)
    expects (a : forall(@N j){j < k ==> P(j)})
    proves (match(c){Zero => k, Succ(p) => match(p){Zero => k, Succ(q) => k + @N(1)}} + @N(0) ==
            match(c){Zero => k, Succ(p) => match(p){Zero => k, Succ(q) => k + @N(1)}});

// The cases of a truth value that is no binder, written and found, beside
// the quantified fact.
law choice_written(@Type A, @Fn<A, bool> f, @Fn<A, @N> g, @Fn<@N, @Prop> P, A x, @N k)
    expects (a : forall(@N j){j < k ==> P(j)}, t : f(x) == true ==> g(x) < k, e : f(x) == false ==> g(x) < k)
    proves (g(x) < k + @N(1))
{
    cases f(x) {
        true => {
            assume h : f(x) == true;
        }

        false => {
            assume h : f(x) == false;
        }
    }
}

law choice(@Type A, @Fn<A, bool> f, @Fn<A, @N> g, @Fn<@N, @Prop> P, A x, @N k)
    expects (a : forall(@N j){j < k ==> P(j)}, t : f(x) == true ==> g(x) < k, e : f(x) == false ==> g(x) < k)
    proves (g(x) < k + @N(1));

// Strong induction from ordinary induction, the motive a definition.
@def below(@Fn<@N, @Prop> P, @N m) : @Prop = forall(@N i) { i < m ==> P(i) };

law strong(@Fn<@N, @Prop> P, @N n)
    expects (step : forall(@N k){below(P, k) ==> P(k)})
    proves (P(n))
{
    let all : below(P, n) = {
        induction n {
            zero => {
            }

            successor(k) => {
                assume ih : below(P, k);
                let pk : P(k) = step(k);
                let next : forall(@N i){i < k + @N(1) ==> P(i)} = {
                    assume b : i < k + @N(1);
                    let c : i < k || i == k = {
                    }
                    cases c {
                        alternative<0> => {
                            assume lt : i < k;
                            exact ih(i);
                        }

                        alternative<1> => {
                            assume e : i == k;
                            rewrite e;
                            exact pk;
                        }
                    }
                }
                exact next;
            }
        }
    }
    exact step(n);
}
