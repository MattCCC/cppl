// What a Law may state of a value of a quotient, and what it states of a value of the carrier alone (SPEC.md
// SCHEMA-086, SCHEMA-087). A lift that respects the relation calls a function, matches on a value or measures
// it, and a Law observes the quotient value by that lift. The negative twins write the call, the match, the
// function or the type in the Law, where it would tell two equal values of the quotient apart.

@inductive Light {
    Stop;
    Go;
    Wait;
}
@quotient Length(@Seq<@Z> a, @Seq<@Z> b) = size(a) == size(b);
@lift length(Length a) : @N = size(a);
@quotient Start(@Fn<@N, @Z> f, @Fn<@N, @Z> g) = f(@N(0)) == g(@N(0));
@lift first(Start f) : @Z = f(@N(0));
@quotient Moving(Light a, Light b) = match(a) {
    Stop => @Z(0), Go => @Z(1), Wait => @Z(0)
}
== match(b) {
    Stop => @Z(0), Go => @Z(1), Wait => @Z(0)
};
@lift speed(Moving l) : @Z = match(l) {
    Stop => @Z(0), Go => @Z(1), Wait => @Z(0)
};
@def head(@Seq<@Z> s, @Z d) : @Z = @N(0) < size(s) ? s[@N(0)] : d;
@def heading(@Fn<@N, @Seq<@Z>> rows) : @N = size(rows(@N(0)));

// The lifts observe the values of the quotients, and equal values alike.
law lifted(Length a, Start f, Moving l, @N n, @Z x, @Z y)
    expects (h : length(a) == n, i : first(f) == x, j : speed(l) == y)
    proves (n == length(a) && x == first(f) && y == speed(l));
law alike(Start f, Start g, Moving l, Moving m)
    expects (h : f == g, i : l == m)
    proves (first(f) == first(g) && speed(l) == speed(m));
law every(Moving m, @Z x)
    expects (h : forall(Moving l){speed(l) == x})
    proves (speed(m) == x);

// The same of values of the carriers.
law called(@Fn<@N, @Z> f, @N n, @Z z)
    expects (h : f(n) == z)
    proves (z == f(n));
law matched(Light l, @Z z)
    expects (h : match(l) { Stop => @Z(0), Go => @Z(1), Wait => @Z(2) } == z)
    proves (z == match(l) { Stop => @Z(0), Go => @Z(1), Wait => @Z(2) });
law selected(Light l, @Seq<@Z> a, @Seq<@Z> b, @Z d, @Z z)
    expects (h : head(match(l){Stop => a, Go => b, Wait => a}, d) == z)
    proves (z == head(match(l){Stop => a, Go => b, Wait => a}, d));
law repeated(@Seq<@Z> a, @N n)
    expects (h : heading(lambda(@N i){a}) == n)
    proves (n == heading(lambda(@N i){a}));
law indexed(@Seq<@Z> a, @Fin<size(a)> i, @Fn<@N, @Prop> P)
    expects (h : P(value(i)))
    proves (P(value(i)));
law measured(@Fn<@N, @N> f, @Fn<@N, @Prop> P)
    expects (h : forall(@Fin<f(@N(1))> i){P(value(i))})
    proves (forall(@Fin<f(@N(1))> i){P(value(i))});
law restricted(@Seq<@Z> a, @Seq<@Z> b, @Subtype(@N n){a == b} x)
    proves (a == b);

int main() {
    return 0;
}
