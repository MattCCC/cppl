// The rational numbers as a quotient of fractions (RFC 0064, SPEC.md
// SCHEMA-086, SCHEMA-087, SCHEMA-088, SCHEMA-096). A pair (n, d) of an integer
// and a natural stands for n / (d + 1), so every denominator is positive, and
// two pairs are the same `Rational` when their cross products are equal. Sum,
// product, negation and strict order are lifts, each proven independent of the
// representative. The Laws `rational_...` state a dense Archimedean ordered
// field that contains the integers; the Laws `ratio_...` are the facts about
// integers and pairs that prove them. Division has no operation: it owes a
// nonzero divisor, so `rational_division_exists` states the quotient and
// `rational_product_cancel` that it is the only one. All of it erases.
#pragma once

// Fractions as pairs.
@def ratio_denominator(@Sigma(@Z n){@N} x) : @Z = toInt(snd(x) + @N(1));
@def ratio_equal(@Sigma(@Z n){@N} x, @Sigma(@Z n){@N} y)
    : @Prop = fst(x) * ratio_denominator(y) == fst(y) * ratio_denominator(x);
@def ratio_less(@Sigma(@Z n){@N} x, @Sigma(@Z n){@N} y)
    : @Prop = fst(x) * ratio_denominator(y) < fst(y) * ratio_denominator(x);
@def ratio_sum(@Sigma(@Z n){@N} x, @Sigma(@Z n){@N} y)
    : @Sigma(@Z n){@N} =
          pair(fst(x) * ratio_denominator(y) + fst(y) * ratio_denominator(x), snd(x) * snd(y) + snd(x) + snd(y));
@def ratio_product(@Sigma(@Z n){@N} x, @Sigma(@Z n){@N} y)
    : @Sigma(@Z n){@N} = pair(fst(x) * fst(y), snd(x) * snd(y) + snd(x) + snd(y));

// Integer arithmetic that the automation does not find by itself. In the Laws
// below a / p, b / q and c / r are fractions with their denominators.
law ratio_cancel(@Z a, @Z b, @Z c)
    expects (p : @Z(0) < c, e : a * c == b * c)
    proves (a == b);
law ratio_scale(@Z a, @Z b, @Z c)
    expects (e : a == b)
    proves (a * c == b * c);
law ratio_raise(@Z a, @Z b, @Z c)
    expects (p : @Z(0) < c, h : a < b)
    proves (a * c < b * c);
law ratio_lower(@Z a, @Z b, @Z c)
    expects (p : @Z(0) < c, h : a * c < b * c)
    proves (a < b);
law ratio_grow(@Z a, @Z c)
    expects (p : @Z(0) < a, h : @Z(0) < c)
    proves (a <= a * c);
law ratio_predecessor(@Z z)
    expects (h : @Z(0) < z)
    proves (exists(@N k){toInt(k + @N(1)) == z});
law ratio_denominator_positive(@Sigma(@Z n){@N} x)
    proves (@Z(0) < ratio_denominator(x));

// Equal cross products are an equivalence.
law ratio_chain(@Z a, @Z p, @Z b, @Z q, @Z c, @Z r)
    expects (g : a * q == b * p, h : b * r == c * q)
    proves ((a * r) * q == (c * p) * q)
{
    let left : (a * q) * r == (b * p) * r = ratio_scale(a * q, b * p, r);
    let right : (b * r) * p == (c * q) * p = ratio_scale(b * r, c * q, p);
}
law ratio_transitive(@Sigma(@Z n){@N} x, @Sigma(@Z n){@N} y, @Sigma(@Z n){@N} z)
    expects (g : ratio_equal(x, y), h : ratio_equal(y, z))
    proves (ratio_equal(x, z))
{
    let q = ratio_denominator_positive(y);
    let t = ratio_chain(fst(x), ratio_denominator(x), fst(y), ratio_denominator(y), fst(z), ratio_denominator(z));
    exact ratio_cancel(fst(x) * ratio_denominator(z), fst(z) * ratio_denominator(x), ratio_denominator(y));
}
@quotient Rational(@Sigma(@Z n){@N} x, @Sigma(@Z n){@N} y) = ratio_equal(x, y);

// The rational n / (d + 1), and an integer as a rational.
@def rational_fraction(@Z n, @N d) : Rational = pair(n, d);
@def rational(@Z n) : Rational = pair(n, @N(0));

// Sum and product respect the relation in each argument.
law ratio_addends(@Z a, @Z p, @Z b, @Z q, @Z c, @Z r)
    expects (h : a * r == c * p)
    proves ((a * q + b * p) * (r * q) == (c * q + b * r) * (p * q))
{
    let s : (a * r) * (q * q) == (c * p) * (q * q) = ratio_scale(a * r, c * p, q * q);
}
law ratio_sum_left(@Sigma(@Z n){@N} x, @Sigma(@Z n){@N} y, @Sigma(@Z n){@N} z)
    expects (h : ratio_equal(x, z))
    proves (ratio_equal(ratio_sum(x, y), ratio_sum(z, y)))
{
    let t = ratio_addends(fst(x), ratio_denominator(x), fst(y), ratio_denominator(y), fst(z), ratio_denominator(z));
}
law ratio_sum_right(@Sigma(@Z n){@N} x, @Sigma(@Z n){@N} y, @Sigma(@Z n){@N} z)
    expects (h : ratio_equal(y, z))
    proves (ratio_equal(ratio_sum(x, y), ratio_sum(x, z)))
{
    let t = ratio_addends(fst(y), ratio_denominator(y), fst(x), ratio_denominator(x), fst(z), ratio_denominator(z));
}
@lift rational_sum(Rational a, Rational b) : Rational = ratio_sum(a, b);

law ratio_factors(@Z a, @Z p, @Z b, @Z q, @Z c, @Z r)
    expects (h : a * r == c * p)
    proves ((a * b) * (r * q) == (c * b) * (p * q))
{
    let s : (a * r) * (b * q) == (c * p) * (b * q) = ratio_scale(a * r, c * p, b * q);
}
law ratio_product_left(@Sigma(@Z n){@N} x, @Sigma(@Z n){@N} y, @Sigma(@Z n){@N} z)
    expects (h : ratio_equal(x, z))
    proves (ratio_equal(ratio_product(x, y), ratio_product(z, y)))
{
    let t = ratio_factors(fst(x), ratio_denominator(x), fst(y), ratio_denominator(y), fst(z), ratio_denominator(z));
}
law ratio_product_right(@Sigma(@Z n){@N} x, @Sigma(@Z n){@N} y, @Sigma(@Z n){@N} z)
    expects (h : ratio_equal(y, z))
    proves (ratio_equal(ratio_product(x, y), ratio_product(x, z)))
{
    let t = ratio_factors(fst(y), ratio_denominator(y), fst(x), ratio_denominator(x), fst(z), ratio_denominator(z));
}
@lift rational_product(Rational a, Rational b) : Rational = ratio_product(a, b);
@lift rational_negative(Rational a) : Rational = pair(@Z(0) - fst(a), snd(a));

// The order respects the relation in each argument.
law ratio_exchange_left(@Z a, @Z p, @Z b, @Z q, @Z c, @Z r)
    expects (h : a * r == c * p, s : @Z(0) < p, t : @Z(0) < r, l : a * q < b * p)
    proves (c * q < b * r)
{
    let up : (a * q) * r < (b * p) * r = ratio_raise(a * q, b * p, r);
    let e : (a * r) * q == (c * p) * q = ratio_scale(a * r, c * p, q);
    let down : (c * q) * p < (b * r) * p = {
    }
    exact ratio_lower(c * q, b * r, p);
}
law ratio_less_left(@Sigma(@Z n){@N} x, @Sigma(@Z n){@N} y, @Sigma(@Z n){@N} z)
    expects (h : ratio_equal(x, z))
    proves (ratio_less(x, y) <==> ratio_less(z, y))
{
    let p = ratio_denominator_positive(x);
    let r = ratio_denominator_positive(z);
    let there : ratio_less(x, y) ==> ratio_less(z, y) = {
        assume l : ratio_less(x, y);
        exact ratio_exchange_left(fst(x), ratio_denominator(x), fst(y), ratio_denominator(y), fst(z),
        ratio_denominator(z));
    }
    let i : ratio_equal(z, x) = {
    }
    let back : ratio_less(z, y) ==> ratio_less(x, y) = {
        assume l : ratio_less(z, y);
        exact ratio_exchange_left(fst(z), ratio_denominator(z), fst(y), ratio_denominator(y), fst(x),
        ratio_denominator(x));
    }
}
law ratio_exchange_right(@Z a, @Z p, @Z b, @Z q, @Z c, @Z r)
    expects (h : b * r == c * q, s : @Z(0) < q, t : @Z(0) < r, l : a * q < b * p)
    proves (a * r < c * p)
{
    let up : (a * q) * r < (b * p) * r = ratio_raise(a * q, b * p, r);
    let e : (b * r) * p == (c * q) * p = ratio_scale(b * r, c * q, p);
    let down : (a * r) * q < (c * p) * q = {
    }
    exact ratio_lower(a * r, c * p, q);
}
law ratio_less_right(@Sigma(@Z n){@N} x, @Sigma(@Z n){@N} y, @Sigma(@Z n){@N} z)
    expects (h : ratio_equal(y, z))
    proves (ratio_less(x, y) <==> ratio_less(x, z))
{
    let q = ratio_denominator_positive(y);
    let r = ratio_denominator_positive(z);
    let there : ratio_less(x, y) ==> ratio_less(x, z) = {
        assume l : ratio_less(x, y);
        exact ratio_exchange_right(fst(x), ratio_denominator(x), fst(y), ratio_denominator(y), fst(z),
        ratio_denominator(z));
    }
    let i : ratio_equal(z, y) = {
    }
    let back : ratio_less(x, z) ==> ratio_less(x, y) = {
        assume l : ratio_less(x, z);
        exact ratio_exchange_right(fst(x), ratio_denominator(x), fst(z), ratio_denominator(z), fst(y),
        ratio_denominator(y));
    }
}
@lift rational_less(Rational a, Rational b) : @Prop = ratio_less(a, b);

// Every rational is a fraction, and fractions compare by cross products.
law rational_as_fraction(Rational a)
    proves (exists(@Z n){exists(@N d){a == rational_fraction(n, d)}});
law rational_fraction_value(@Z n, @N d)
    proves (rational_product(rational_fraction(n, d), rational(toInt(d + @N(1)))) == rational(n));
law rational_fraction_equal(@Z m, @N c, @Z n, @N d)
    proves (rational_fraction(m, c) == rational_fraction(n, d) <==> m * toInt(d + @N(1)) == n * toInt(c + @N(1)));
law rational_fraction_less(@Z m, @N c, @Z n, @N d)
    proves (rational_less(rational_fraction(m, c), rational_fraction(n, d)) <==>
           m * toInt(d + @N(1)) < n * toInt(c + @N(1)));

// The integers inside the rationals.
law rational_embeds_equal(@Z m, @Z n)
    proves (rational(m) == rational(n) <==> m == n);
law rational_embeds_less(@Z m, @Z n)
    proves (rational_less(rational(m), rational(n)) <==> m < n);
law rational_embeds_sum(@Z m, @Z n)
    proves (rational_sum(rational(m), rational(n)) == rational(m + n + @Z(1)));
law rational_embeds_product(@Z m, @Z n)
    proves (rational_product(rational(m), rational(n)) == rational(m * n));
law rational_embeds_negative(@Z m)
    proves (rational_negative(rational(m)) == rational(@Z(0) - m));

// A commutative ring.
law rational_sum_commutative(Rational a, Rational b)
    proves (rational_sum(a, b) == rational_sum(b, a));
law rational_sum_associative(Rational a, Rational b, Rational c)
    proves (rational_sum(rational_sum(a, b), c) == rational_sum(a, rational_sum(b, c)));
law rational_sum_zero(Rational a)
    proves (rational_sum(a, rational(@Z(0))) == a);
law rational_sum_negative(Rational a)
    proves (rational_sum(a, rational_negative(a)) == rational(@Z(0)));
law rational_product_commutative(Rational a, Rational b)
    proves (rational_product(a, b) == rational_product(b, a));
law rational_product_associative(Rational a, Rational b, Rational c)
    proves (rational_product(rational_product(a, b), c) == rational_product(a, rational_product(b, c)));
law rational_product_one(Rational a)
    proves (rational_product(a, rational(@Z(1))) == a);
law rational_product_zero(Rational a)
    proves (rational_product(a, rational(@Z(0))) == rational(@Z(0)));
law rational_product_negative(Rational a, Rational b)
    proves (rational_product(rational_negative(a), b) == rational_negative(rational_product(a, b)));
law rational_product_distributive(Rational a, Rational b, Rational c)
    proves (rational_product(a, rational_sum(b, c)) == rational_sum(rational_product(a, b), rational_product(a, c)));

// A field: a product is zero only at a zero factor, a factor other than zero
// cancels, and every division by a value other than zero has a quotient.
law ratio_zero_factor(@Z a, @Z b)
    expects (h : a * b == @Z(0))
    proves (a == @Z(0) || b == @Z(0));
law ratio_zero_product(@Sigma(@Z n){@N} x, @Sigma(@Z n){@N} y)
    expects (h : ratio_equal(ratio_product(x, y), pair(@Z(0), @N(0))))
    proves (ratio_equal(x, pair(@Z(0), @N(0))) || ratio_equal(y, pair(@Z(0), @N(0))))
{
    let e : fst(x) * fst(y) == @Z(0) = {
    }
    let z = ratio_zero_factor(fst(x), fst(y));
}
law rational_zero_product(Rational a, Rational b)
    expects (h : rational_product(a, b) == rational(@Z(0)))
    proves (a == rational(@Z(0)) || b == rational(@Z(0)))
{
    exact ratio_zero_product(a, b);
}
law ratio_common_factor(@Z a, @Z p, @Z b, @Z q, @Z c, @Z r)
    expects (s : @Z(0) < r, n : !(c == @Z(0)), h : (a * c) * (q * r) == (b * c) * (p * r))
    proves (a * q == b * p)
{
    let one : ((a * q - b * p) * c) * r == @Z(0) * r = {
    }
    let two : (a * q - b * p) * c == @Z(0) = ratio_cancel((a * q - b * p) * c, @Z(0), r);
}
law ratio_product_cancel(@Sigma(@Z n){@N} x, @Sigma(@Z n){@N} y, @Sigma(@Z n){@N} z)
    expects (n : !ratio_equal(z, pair(@Z(0), @N(0))), h : ratio_equal(ratio_product(x, z), ratio_product(y, z)))
    proves (ratio_equal(x, y))
{
    let r = ratio_denominator_positive(z);
    let m : !(fst(z) == @Z(0)) = {
    }
    let e : (fst(x) * fst(z)) * (ratio_denominator(y) * ratio_denominator(z)) ==
            (fst(y) * fst(z)) * (ratio_denominator(x) * ratio_denominator(z)) = {
    }
    exact ratio_common_factor(fst(x), ratio_denominator(x), fst(y), ratio_denominator(y), fst(z),
                                  ratio_denominator(z));
}
law rational_product_cancel(Rational a, Rational b, Rational c)
    expects (n : !(c == rational(@Z(0))), h : rational_product(a, c) == rational_product(b, c))
    proves (a == b)
{
    exact ratio_product_cancel(a, b, c);
}
// For b == k > 0 the fraction (a * q) / (p * k) is (a / p) / (b / q).
law ratio_division_order(@Z a, @Z p, @Z b, @Z q, @Z k)
    expects (e : k == b)
    proves ((b * (a * q)) * p == a * (q * (p * k)));
law ratio_quotient(@Sigma(@Z n){@N} x, @Sigma(@Z n){@N} y, @Z n, @N d)
    expects (h : ratio_equal(ratio_product(y, pair(n, d)), x))
    proves (exists(@Z m){exists(@N c){ratio_equal(ratio_product(y, pair(m, c)), x)}});
law ratio_division_exists(@Sigma(@Z n){@N} x, @Sigma(@Z n){@N} y)
    expects (h : !ratio_equal(y, pair(@Z(0), @N(0))))
    proves (exists(@Z m){exists(@N c){ratio_equal(ratio_product(y, pair(m, c)), x)}})
{
    let sign : @Z(0) < fst(y) || fst(y) < @Z(0) = {
    }
    cases sign {
        alternative<0> => {
            let w = ratio_predecessor(fst(y));
            decompose w {
                components(k, e) => {
                    let s = ratio_division_order(fst(x), ratio_denominator(x), fst(y), ratio_denominator(y),
                                                 toInt(k + @N(1)));
                    exact ratio_quotient(x, y, fst(x) * ratio_denominator(y), snd(x) * k + snd(x) + k);
                }
            }
        }

        alternative<1> => {
            let p : @Z(0) < @Z(0) - fst(y) = {
            }
            let w = ratio_predecessor(@Z(0) - fst(y));
            decompose w {
                components(k, e) => {
                    let s = ratio_division_order(fst(x), ratio_denominator(x), @Z(0) - fst(y), ratio_denominator(y),
                                                 toInt(k + @N(1)));
                    exact ratio_quotient(x, y, @Z(0) - fst(x) * ratio_denominator(y), snd(x) * k + snd(x) + k);
                }
            }
        }
    }
}
law rational_division_exists(Rational a, Rational b)
    expects (h : !(b == rational(@Z(0))))
    proves (exists(@Z m){exists(@N c){rational_product(b, rational_fraction(m, c)) == a}})
{
    exact ratio_division_exists(a, b);
}

// A strict total order that sums and products by a positive factor keep.
law rational_less_irreflexive(Rational a)
    proves (!rational_less(a, a));
law rational_less_asymmetric(Rational a, Rational b)
    expects (h : rational_less(a, b))
    proves (!rational_less(b, a) && !(a == b));
law rational_less_total(Rational a, Rational b)
    proves (rational_less(a, b) || a == b || rational_less(b, a));
law rational_negative_less(Rational a, Rational b)
    proves (rational_less(rational_negative(a), rational_negative(b)) <==> rational_less(b, a));
law ratio_less_transitive(@Sigma(@Z n){@N} x, @Sigma(@Z n){@N} y, @Sigma(@Z n){@N} z)
    expects (g : ratio_less(x, y), h : ratio_less(y, z))
    proves (ratio_less(x, z))
{
    let p = ratio_denominator_positive(x);
    let q = ratio_denominator_positive(y);
    let r = ratio_denominator_positive(z);
    let one : (fst(x) * ratio_denominator(y)) * ratio_denominator(z) <
              (fst(y) * ratio_denominator(x)) * ratio_denominator(z) = {
        exact ratio_raise(fst(x) * ratio_denominator(y), fst(y) * ratio_denominator(x), ratio_denominator(z));
    }
    let two : (fst(y) * ratio_denominator(z)) * ratio_denominator(x) <
              (fst(z) * ratio_denominator(y)) * ratio_denominator(x) = {
        exact ratio_raise(fst(y) * ratio_denominator(z), fst(z) * ratio_denominator(y), ratio_denominator(x));
    }
    let both : (fst(x) * ratio_denominator(z)) * ratio_denominator(y) <
               (fst(z) * ratio_denominator(x)) * ratio_denominator(y) = {
    }
    exact ratio_lower(fst(x) * ratio_denominator(z), fst(z) * ratio_denominator(x), ratio_denominator(y));
}
law rational_less_transitive(Rational a, Rational b, Rational c)
    expects (g : rational_less(a, b), h : rational_less(b, c))
    proves (rational_less(a, c))
{
    exact ratio_less_transitive(a, b, c);
}
law ratio_sum_order(@Z a, @Z p, @Z b, @Z q, @Z c, @Z r)
    expects (s : @Z(0) < r, h : a * q < b * p)
    proves ((a * r + c * p) * (q * r) < (b * r + c * q) * (p * r))
{
    let t : @Z(0) < r * r = {
    }
    let up : (a * q) * (r * r) < (b * p) * (r * r) = ratio_raise(a * q, b * p, r * r);
}
law ratio_sum_less(@Sigma(@Z n){@N} x, @Sigma(@Z n){@N} y, @Sigma(@Z n){@N} z)
    expects (h : ratio_less(x, y))
    proves (ratio_less(ratio_sum(x, z), ratio_sum(y, z)))
{
    let r = ratio_denominator_positive(z);
    let t = ratio_sum_order(fst(x), ratio_denominator(x), fst(y), ratio_denominator(y), fst(z), ratio_denominator(z));
}
law rational_sum_less(Rational a, Rational b, Rational c)
    expects (h : rational_less(a, b))
    proves (rational_less(rational_sum(a, c), rational_sum(b, c)))
{
    exact ratio_sum_less(a, b, c);
}
law ratio_scale_order(@Z a, @Z p, @Z b, @Z q, @Z c, @Z r)
    expects (s : @Z(0) < r, k : @Z(0) < c, h : a * q < b * p)
    proves ((a * c) * (q * r) < (b * c) * (p * r))
{
    let t : @Z(0) < c * r = {
    }
    let up : (a * q) * (c * r) < (b * p) * (c * r) = ratio_raise(a * q, b * p, c * r);
}
law ratio_product_less(@Sigma(@Z n){@N} x, @Sigma(@Z n){@N} y, @Sigma(@Z n){@N} z)
    expects (h : ratio_less(x, y), k : ratio_less(pair(@Z(0), @N(0)), z))
    proves (ratio_less(ratio_product(x, z), ratio_product(y, z)))
{
    let r = ratio_denominator_positive(z);
    let c : @Z(0) < fst(z) = {
    }
    let t = ratio_scale_order(fst(x), ratio_denominator(x), fst(y), ratio_denominator(y), fst(z), ratio_denominator(z));
}
law rational_product_less(Rational a, Rational b, Rational c)
    expects (h : rational_less(a, b), k : rational_less(rational(@Z(0)), c))
    proves (rational_less(rational_product(a, c), rational_product(b, c)))
{
    exact ratio_product_less(a, b, c);
}

// Dense: between a / p and b / q lies (a * q + b * p) / (2 * p * q).
law ratio_middle_order(@Z a, @Z p, @Z b, @Z q)
    expects (s : @Z(0) < p, t : @Z(0) < q, h : a * q < b * p)
    proves (a * (p * q + p * q) < (a * q + b * p) * p && (a * q + b * p) * q < b * (p * q + p * q))
{
    let left : (a * q) * p < (b * p) * p = ratio_raise(a * q, b * p, p);
    let right : (a * q) * q < (b * p) * q = ratio_raise(a * q, b * p, q);
}
law ratio_middle(@Sigma(@Z n){@N} x, @Sigma(@Z n){@N} y, @Z n, @N d)
    expects (g : ratio_less(x, pair(n, d)), h : ratio_less(pair(n, d), y))
    proves (exists(@Z m){exists(@N c){ratio_less(x, pair(m, c)) && ratio_less(pair(m, c), y)}});
law ratio_dense(@Sigma(@Z n){@N} x, @Sigma(@Z n){@N} y)
    expects (h : ratio_less(x, y))
    proves (exists(@Z m){exists(@N c){ratio_less(x, pair(m, c)) && ratio_less(pair(m, c), y)}})
{
    let p = ratio_denominator_positive(x);
    let q = ratio_denominator_positive(y);
    let t = ratio_middle_order(fst(x), ratio_denominator(x), fst(y), ratio_denominator(y));
    exact ratio_middle(x, y, fst(x) * ratio_denominator(y) + fst(y) * ratio_denominator(x),
                       @N(2) * (snd(x) * snd(y) + snd(x) + snd(y)) + @N(1));
}
law rational_dense(Rational a, Rational b)
    expects (h : rational_less(a, b))
    proves (exists(@Z m){exists(@N c){rational_less(a, rational_fraction(m, c)) &&
                                      rational_less(rational_fraction(m, c), b)}})
{
    exact ratio_dense(a, b);
}

// Archimedean: some multiple of a positive v / p is above u / q.
law ratio_multiple_order(@Z v, @Z p, @Z u, @Z q)
    expects (s : @Z(0) < p, t : @Z(0) < q, k : @Z(0) < v, h : @Z(0) <= u)
    proves (u * p < (((u + @Z(1)) * p) * v) * q)
{
    let a : @Z(0) < v * q = {
    }
    let b : @Z(0) < (u + @Z(1)) * p = {
    }
    let c = ratio_grow((u + @Z(1)) * p, v * q);
}
law ratio_multiple(@Sigma(@Z n){@N} x, @Sigma(@Z n){@N} y, @Z n)
    expects (h : ratio_less(y, ratio_product(pair(n, @N(0)), x)))
    proves (exists(@Z m){ratio_less(y, ratio_product(pair(m, @N(0)), x))});
law ratio_archimedean(@Sigma(@Z n){@N} x, @Sigma(@Z n){@N} y)
    expects (h : ratio_less(pair(@Z(0), @N(0)), x))
    proves (exists(@Z m){ratio_less(y, ratio_product(pair(m, @N(0)), x))})
{
    let p = ratio_denominator_positive(x);
    let q = ratio_denominator_positive(y);
    let v : @Z(0) < fst(x) = {
    }
    let sign : fst(y) < @Z(0) || @Z(0) <= fst(y) = {
    }
    cases sign {
        alternative<0> => {
            let b : fst(y) * ratio_denominator(x) < @Z(0) * ratio_denominator(x) = {
                exact ratio_raise(fst(y), @Z(0), ratio_denominator(x));
            }
            exact ratio_multiple(x, y, @Z(0));
        }

        alternative<1> => {
            let t = ratio_multiple_order(fst(x), ratio_denominator(x), fst(y), ratio_denominator(y));
            exact ratio_multiple(x, y, (fst(y) + @Z(1)) * ratio_denominator(x));
        }
    }
}
law rational_archimedean(Rational a, Rational b)
    expects (h : rational_less(rational(@Z(0)), a))
    proves (exists(@Z m){rational_less(b, rational_product(rational(m), a))})
{
    exact ratio_archimedean(a, b);
}
