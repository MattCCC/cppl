// The Law before the quotient assumes a premise that the transitivity claim does not have. That it
// happens to hold does not matter: the Law has another statement and does not prove the claim
// (SPEC.md SCHEMA-096). Accepted twin: fixtures/typed_quotient_rational.cpp.

@def cross(@Sigma(@Z n){@N} x, @Sigma(@Z n){@N} y) : @Prop =
    fst(x) * toInt(snd(y) + @N(1)) == fst(y) * toInt(snd(x) + @N(1));

law cancel(@Z a, @Z b, @Z c) expects (p : @Z(0) < c, e : a * c == b * c) proves (a == b);
law scaled(@Z a, @Z b, @Z c) expects (e : a == b) proves (a * c == b * c);

law chained(@Z a, @Z b, @Z c, @Z d, @Z e, @Z f)
    expects (g : a * e == c * d, h : c * f == b * e)
    proves ((a * f) * e == (b * d) * e)
{
    let left : (a * e) * f == (c * d) * f = scaled(a * e, c * d, f);
    let right : (c * f) * d == (b * e) * d = scaled(c * f, b * e, d);
}

law crossTransitive(@Sigma(@Z n){@N} x, @Sigma(@Z n){@N} y, @Sigma(@Z n){@N} z)
    expects (g : cross(x, y), h : cross(y, z), s : @Z(0) < toInt(snd(y) + @N(1)))
    proves (cross(x, z))
{
    let t = chained(fst(x), fst(z), fst(y), toInt(snd(x) + @N(1)), toInt(snd(y) + @N(1)), toInt(snd(z) + @N(1)));
    exact cancel(fst(x) * toInt(snd(z) + @N(1)), fst(z) * toInt(snd(x) + @N(1)), toInt(snd(y) + @N(1)));
}

@quotient Fraction(@Sigma(@Z n){@N} x, @Sigma(@Z n){@N} y) = cross(x, y);

law reflexive(Fraction a) proves (a == a);

int main() {
    return 0;
}
