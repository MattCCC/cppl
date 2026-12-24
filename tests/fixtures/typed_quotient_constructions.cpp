// What a definition or lift builds from a value of a quotient (SPEC.md SCHEMA-085, SCHEMA-087). Its body sees the
// carrier value of each quotient parameter, and of a quotient result: a collection is built from it, a literal
// without a written type has the type of the carrier, and a quotient over functions is applied as a function. A
// quotient value in evidence stands for its carrier value too (SCHEMA-077). The negative twins build a collection
// from a quotient value in the statement of a Law, or give a term of a proof the type of the quotient.

@quotient Length(@Seq<@Z> a, @Seq<@Z> b) = size(a) == size(b);
@lift length(Length a) : @N = size(a);
@lift joined(Length a, Length b) : Length = concat(a, b);
@lift longer(Length a, @Z x) : Length = concat(a, @Seq<@Z>{x});
@lift changed(Length a, @N i, @Z x) : Length = update(a, i, x);
@lift turned(Length a) : Length = reverse(a);
@lift nothing(Length a) : Length = {};

law additive(Length a, Length b)
    proves (length(joined(a, b)) == length(a) + length(b));
law commutes(Length a, Length b)
    proves (joined(a, b) == joined(b, a));
law longer_by_one(Length a, @Z x)
    proves (length(longer(a, x)) == length(a) + @N(1));
law as_long(Length a, @N i, @Z x)
    proves (changed(turned(a), i, x) == a);
law empty(Length a, Length b)
    proves (nothing(a) == nothing(b) && length(nothing(a)) == @N(0));

// The result of a lift is a carrier value in the body of another one, and so is an argument.
@lift thrice(Length a) : Length = concat(joined(a, a), a);
@lift padded(Length a) : Length = joined(a, {});
law tripled(Length a)
    proves (length(thrice(a)) == length(a) + length(a) + length(a));
law unpadded(Length a)
    proves (padded(a) == a);

// Only the result is a value of the quotient.
@def plain(@Seq<@Z> a, @Seq<@Z> b) : Length = concat(a, b);
law swapped(@Seq<@Z> a, @Seq<@Z> b)
    proves (plain(a, b) == plain(b, a));

// Membership, an insertion and a conversion of a carrier value.
@quotient Elements(@Seq<@Z> a, @Seq<@Z> b) = forall(@Z x) { contains(a, x) <==> contains(b, x) };
@lift has(Elements a, @Z x) : @Prop = contains(a, x);
law held(Elements a, Elements b, @Z x)
    expects (h : a == b)
    proves (has(a, x) <==> has(b, x));
@quotient Beyond(@Set<@Z> a, @Set<@Z> b) = forall(@Z x) {
    @Z(0) < x ==> (contains(a, x) <==> contains(b, x))
};
@lift within(Beyond a, @Z x) : Beyond = insert(a, x);
law unseen(Beyond a, @Z x)
    expects (h : x < @Z(0))
    proves (within(a, x) == a);
@quotient Same(@N a, @N b) = forall(@N k) { a + k == b + k };
@lift integer(Same a) : @Z = @Z(a);
law equal(Same a, Same b)
    expects (h : a == b)
    proves (integer(a) == integer(b));

// A Boolean literal is a value of a `bool` carrier, as a result and as an argument.
@quotient Either(bool a, bool b) = forall(@N n) { n == n };
@lift decided(Either a, bool c) : Either = c == true ? a : false;
@lift settled(Either a) : Either = decided(true, false);
@lift always(Either a) : Either = true;
law either(Either a, Either b, bool c)
    proves (decided(a, c) == settled(b));
law constant(Either a, Either b)
    proves (always(a) == b);

// A function of the carrier is applied to literals of its domain, and to each element of a sequence.
@quotient Start(@Fn<@Seq<@Z>, @Z> f, @Fn<@Seq<@Z>, @Z> g) = f({}) == g({});
@lift begun(Start f) : @Z = f({});
law begins(Start f, Start g)
    expects (h : f == g)
    proves (begun(f) == begun(g));
@quotient Origin(@Fn<@Z, @Z> f, @Fn<@Z, @Z> g) = f(@Z(0)) == g(@Z(0));
@lift imaged(Origin f, Length a) : Length = transform(a, f);
law image(Origin f, Origin g, Length a)
    proves (imaged(f, a) == imaged(g, a));

// The terms at which a Law and a fact stand, and a term that a proof names.
law counted(@Seq<@Z> s)
    proves (size(s) + @N(1) == @N(1) + size(s));
law at_law(Length a, Length b)
    proves (length(joined(a, b)) + @N(1) == @N(1) + length(joined(a, b)))
{
    exact counted(concat(a, b));
}
law at_fact(Length a, Length b, @Fn<@N, @Prop> P)
    expects (p : forall(@Seq<@Z> s) { P(size(s)) })
    proves (P(length(joined(a, b))))
{
    exact p(concat(a, b));
}
law named(Length a, Length b)
    proves (length(joined(a, b)) + @N(1) == @N(1) + length(joined(a, b)))
{
    let s : @Seq<@Z> = concat(a, b);
    let h = counted(s);
    exact h;
}

int main() {
    return 0;
}
