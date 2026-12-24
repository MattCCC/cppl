// Proof bindings about values of a quotient that write no proposition (SPEC.md SCHEMA-077, SCHEMA-086;
// RFC 0064). Such a binding states over the carriers what its evidence establishes, which no proposition
// of the source may state of a quotient value. The other facts and the goal stand beside it as the reader
// reads them, and the Law itself is claimed as it is written.

@quotient Length(@Seq<@Z> a, @Seq<@Z> b) = size(a) == size(b);
@lift length(Length a) : @N = size(a);
@quotient Shift(@Z x, @Z y) = forall(@N k) { x + toInt(k) == y + toInt(k) };
@lift amount(Shift a) : @Z = a;
@lift raised(Shift a) : Shift = a + @Z(1);
@quotient Pointwise(@Fn<@N, @Z> f, @Fn<@N, @Z> g) = forall(@N i) { f(i) == g(i) };

// The claims of a declaration are the evidence. The second binding of `chained` owes what the first states.
law turned(Length a, Length b)
    expects (h : a == b)
    proves (b == a)
{
    let r = LengthSymmetric(a, b);
    exact r;
}
law chained(Length a, Length b, Length c, Length d)
    expects (g : a == b, h : b == c, i : c == d)
    proves (a == d)
{
    let r = LengthTransitive(a, b, c);
    let s = LengthTransitive(a, c, d);
    exact s;
}

// Over a function carrier the bindings call the values.
law back(Pointwise f, Pointwise g, Pointwise h)
    expects (p : f == g, q : g == h)
    proves (h == f)
{
    let r = PointwiseTransitive(f, g, h);
    let s = PointwiseSymmetric(f, h);
    exact s;
}

// The automation closes the goal from a binding and from a proposition written beside it.
law counted(Length a, Length b, @N n)
    expects (h : a == b, g : length(b) == n)
    proves (length(a) == n)
{
    let r = lengthIndependent(a, b);
    let s : length(b) == n = g;
}

// The equation that a binding states rewrites the goal.
law carried(Length a, Length b, @Fn<@N, @Prop> P)
    expects (h : a == b, p : P(length(b)))
    proves (P(length(a)))
{
    let r = lengthIndependent(a, b);
    rewrite r;
    exact p;
}

// A quantified value of the quotient is introduced before a binding about it, or after one.
law around(Length a, Length b)
    expects (h : a == b)
    proves (forall(Length x){x == a ==> b == x})
{
    assume e : x == a;
    let r = LengthTransitive(x, a, b);
    exact LengthSymmetric(x, b);
}
law within(Length a, Length b)
    expects (h : a == b)
    proves (forall(Length x){x == b ==> x == a})
{
    let r = LengthSymmetric(a, b);
    assume e : x == b;
    exact LengthTransitive(x, b, a);
}

// A read names the binding that states its bound.
law below(Length a, @Seq<@Z> s, @N n)
    expects (h : length(a) < n, g : n < size(s))
    proves (length(a) < size(s));
law reached(@Prop G, Length a, @Seq<@Z> s, @N n, @Z z)
    expects (h : length(a) < n, g : n < size(s), k : forall(@N i){i < size(s) ==> s[i] == z},
             w : forall(@Z x){x == z ==> G})
    proves (G)
{
    let r = below(a, s, n);
    let v : at(s, length(a), r) == z = k(length(a));
    exact w(at(s, length(a), r));
}

// A fact at a lift, alone and behind an antecedent that the premise `p` states.
law lifted(Length a, Shift q, @Fn<@Z, @Prop> P)
    expects (h : forall(Shift x){P(amount(x))})
    proves (P(amount(raised(q))))
{
    exact h(raised(q));
}
law owed(Length a, Shift q, @Fn<@Z, @Prop> P, @Fn<@Z, @Prop> Q)
    expects (h : forall(Shift x){P(amount(x)) ==> Q(amount(x))}, p : P(amount(raised(q))))
    proves (Q(amount(raised(q))))
{
    exact h(raised(q));
}

// A fact and an earlier Law at a lift beside a binding about another quotient.
law beside(Length a, Length b, Shift q, @Fn<@Z, @Prop> P)
    expects (e : a == b, h : forall(Shift x){P(amount(x))})
    proves (b == a && P(amount(raised(q))) && P(amount(raised(raised(q)))))
{
    let r = LengthSymmetric(a, b);
    let s = h(raised(q));
    let t = lifted(a, raised(q), P);
}

int main() {
    return 0;
}
