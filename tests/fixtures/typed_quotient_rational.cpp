// Rational numbers as a quotient of pairs (SPEC.md SCHEMA-086, SCHEMA-087, SCHEMA-096; RFC 0064): a
// numerator of @Z and a denominator that exceeds a natural by one. The automation proves the relation
// reflexive and symmetric. Written Laws over the pairs prove it transitive and prove that each lift
// respects it, and each declaration takes the Law that has its claim's statement. Every Law after a
// declaration may cite its claims by name.

@def cross(@Sigma(@Z n){@N} x, @Sigma(@Z n){@N} y)
    : @Prop = fst(x) * toInt(snd(y) + @N(1)) == fst(y) * toInt(snd(x) + @N(1));
@def before(@Sigma(@Z n){@N} x, @Sigma(@Z n){@N} y)
    : @Prop = fst(x) * toInt(snd(y) + @N(1)) < fst(y) * toInt(snd(x) + @N(1));
@def sum(@Sigma(@Z n){@N} x, @Sigma(@Z n){@N} y)
    : @Sigma(@Z n){@N} =
          pair(fst(x) * toInt(snd(y) + @N(1)) + fst(y) * toInt(snd(x) + @N(1)), snd(x) * snd(y) + snd(x) + snd(y));

law cancel(@Z a, @Z b, @Z c)
    expects (p : @Z(0) < c, e : a * c == b * c)
    proves (a == b);
law scaled(@Z a, @Z b, @Z c)
    expects (e : a == b)
    proves (a * c == b * c);
law raised(@Z a, @Z b, @Z c)
    expects (p : @Z(0) < c, h : a < b)
    proves (a * c < b * c);
law lowered(@Z a, @Z b, @Z c)
    expects (p : @Z(0) < c, h : a * c < b * c)
    proves (a < b);

law chained(@Z a, @Z b, @Z c, @Z d, @Z e, @Z f)
    expects (g : a * e == c * d, h : c * f == b * e)
    proves ((a * f) * e == (b * d) * e)
{
    let left : (a * e) * f == (c * d) * f = scaled(a * e, c * d, f);
    let right : (c * f) * d == (b * e) * d = scaled(c * f, b * e, d);
}

law crossTransitive(@Sigma(@Z n){@N} x, @Sigma(@Z n){@N} y, @Sigma(@Z n){@N} z)
    expects (g : cross(x, y), h : cross(y, z))
    proves (cross(x, z))
{
    let s : @Z(0) < toInt(snd(y) + @N(1)) = {
    }
    let t = chained(fst(x), fst(z), fst(y), toInt(snd(x) + @N(1)), toInt(snd(y) + @N(1)), toInt(snd(z) + @N(1)));
    exact cancel(fst(x) * toInt(snd(z) + @N(1)), fst(z) * toInt(snd(x) + @N(1)), toInt(snd(y) + @N(1)));
}

@quotient Fraction(@Sigma(@Z n){@N} x, @Sigma(@Z n){@N} y) = cross(x, y);

law addends(@Z a, @Z p, @Z b, @Z q, @Z c, @Z r)
    expects (h : a * r == c * p)
    proves ((a * q + b * p) * (r * q) == (c * q + b * r) * (p * q))
{
    let s : (a * r) * (q * q) == (c * p) * (q * q) = scaled(a * r, c * p, q * q);
}

// The claim of the first parameter of `plus`, then the claim of the second.
law sumLeft(@Sigma(@Z n){@N} x, @Sigma(@Z n){@N} y, @Sigma(@Z n){@N} z)
    expects (h : cross(x, z))
    proves (cross(sum(x, y), sum(z, y)))
{
    let t = addends(fst(x), toInt(snd(x) + @N(1)), fst(y), toInt(snd(y) + @N(1)), fst(z), toInt(snd(z) + @N(1)));
}

law sumRight(@Sigma(@Z n){@N} x, @Sigma(@Z n){@N} y, @Sigma(@Z n){@N} z)
    expects (h : cross(y, z))
    proves (cross(sum(x, y), sum(x, z)))
{
    let t = addends(fst(y), toInt(snd(y) + @N(1)), fst(x), toInt(snd(x) + @N(1)), fst(z), toInt(snd(z) + @N(1)));
}

@lift plus(Fraction a, Fraction b) : Fraction = sum(a, b);

law exchanged(@Z a, @Z p, @Z b, @Z q, @Z c, @Z r)
    expects (h : a * r == c * p, s : @Z(0) < p, t : @Z(0) < r, l : a * q < b * p)
    proves (c * q < b * r)
{
    let up : (a * q) * r < (b * p) * r = raised(a * q, b * p, r);
    let e : (a * r) * q == (c * p) * q = scaled(a * r, c * p, q);
    let down : (c * q) * p < (b * r) * p = {
    }
    exact lowered(c * q, b * r, p);
}

// The claims of a lift that returns a proposition are equivalences.
law beforeLeft(@Sigma(@Z n){@N} x, @Sigma(@Z n){@N} y, @Sigma(@Z n){@N} z)
    expects (h : cross(x, z))
    proves (before(x, y) <==> before(z, y))
{
    let p : @Z(0) < toInt(snd(x) + @N(1)) = {
    }
    let r : @Z(0) < toInt(snd(z) + @N(1)) = {
    }
    let there : before(x, y) ==> before(z, y) = {
        assume l : before(x, y);
        exact exchanged(fst(x), toInt(snd(x) + @N(1)), fst(y), toInt(snd(y) + @N(1)), fst(z), toInt(snd(z) + @N(1)));
    }
    let i : cross(z, x) = {
    }
    let back : before(z, y) ==> before(x, y) = {
        assume l : before(z, y);
        exact exchanged(fst(z), toInt(snd(z) + @N(1)), fst(y), toInt(snd(y) + @N(1)), fst(x), toInt(snd(x) + @N(1)));
    }
}

law exchangedRight(@Z a, @Z p, @Z b, @Z q, @Z c, @Z r)
    expects (h : b * r == c * q, s : @Z(0) < q, t : @Z(0) < r, l : a * q < b * p)
    proves (a * r < c * p)
{
    let up : (a * q) * r < (b * p) * r = raised(a * q, b * p, r);
    let e : (b * r) * p == (c * q) * p = scaled(b * r, c * q, p);
    let down : (a * r) * q < (c * p) * q = {
    }
    exact lowered(a * r, c * p, q);
}

law beforeRight(@Sigma(@Z n){@N} x, @Sigma(@Z n){@N} y, @Sigma(@Z n){@N} z)
    expects (h : cross(y, z))
    proves (before(x, y) <==> before(x, z))
{
    let q : @Z(0) < toInt(snd(y) + @N(1)) = {
    }
    let r : @Z(0) < toInt(snd(z) + @N(1)) = {
    }
    let there : before(x, y) ==> before(x, z) = {
        assume l : before(x, y);
        exact exchangedRight(fst(x), toInt(snd(x) + @N(1)), fst(y), toInt(snd(y) + @N(1)), fst(z),
                             toInt(snd(z) + @N(1)));
    }
    let i : cross(z, y) = {
    }
    let back : before(x, z) ==> before(x, y) = {
        assume l : before(x, z);
        exact exchangedRight(fst(x), toInt(snd(x) + @N(1)), fst(z), toInt(snd(z) + @N(1)), fst(y),
                             toInt(snd(y) + @N(1)));
    }
}

@lift less(Fraction a, Fraction b) : @Prop = before(a, b);

law commutes(Fraction a, Fraction b)
    proves (plus(a, b) == plus(b, a));

// Later Laws cite the claims of the declarations by name.
law chain(Fraction a, Fraction b, Fraction c)
    expects (g : a == b, h : b == c)
    proves (a == c)
{
    exact FractionTransitive(a, b, c);
}

law same(Fraction a, Fraction b, Fraction c)
    expects (g : a == b)
    proves (plus(a, c) == plus(b, c))
{
    let s : plus(a, c) == plus(b, c) = plusIndependent(a, c, b);
    exact s;
}

law below(Fraction a, Fraction b, Fraction c)
    expects (g : a == b, l : less(a, c))
    proves (less(b, c))
{
    let s : less(a, c) <==> less(b, c) = lessIndependent(a, c, b);
}

int main() {
    return 0;
}
