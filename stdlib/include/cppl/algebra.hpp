// Abstract algebra and orders: each property and structure is a definition
// over explicit operations, and each Law is stated once over the structure
// and proven once (SPEC.md SCHEMA-001, SCHEMA-006, SCHEMA-066, SCHEMA-070).
// A Law applies to any carrier and operations by ordinary invocation; its
// structure premises are then owed at those arguments. All of it erases.
#pragma once

@def associative(@Type T, @Fn<T, T, T> f) : @Prop = forall(T a, T b, T c) { f(f(a, b), c) == f(a, f(b, c)) };
@def commutative(@Type T, @Fn<T, T, T> f) : @Prop = forall(T a, T b) { f(a, b) == f(b, a) };
@def identity(@Type T, @Fn<T, T, T> f, T e) : @Prop = forall(T a) { f(e, a) == a && f(a, e) == a };
@def inverse(@Type T, @Fn<T, T, T> f, T e, @Fn<T, T> inv)
    : @Prop = forall(T a) {
          f(inv(a), a) == e && f(a, inv(a)) == e
      };
@def absorbing(@Type T, @Fn<T, T, T> f, T z) : @Prop = forall(T a) { f(z, a) == z && f(a, z) == z };
@def distributive(@Type T, @Fn<T, T, T> mul, @Fn<T, T, T> add)
    : @Prop = forall(T a, T b, T c) {
          mul(a, add(b, c)) == add(mul(a, b), mul(a, c)) && mul(add(a, b), c) == add(mul(a, c), mul(b, c))
      };
@def absorptive(@Type T, @Fn<T, T, T> meet, @Fn<T, T, T> join)
    : @Prop = forall(T a, T b) {
          meet(a, join(a, b)) == a && join(a, meet(a, b)) == a
      };

@def semigroup(@Type T, @Fn<T, T, T> f) : @Prop = associative(T, f);
@def monoid(@Type T, @Fn<T, T, T> f, T e) : @Prop = semigroup(T, f) && identity(T, f, e);
@def commutative_monoid(@Type T, @Fn<T, T, T> f, T e) : @Prop = monoid(T, f, e) && commutative(T, f);
@def group(@Type T, @Fn<T, T, T> f, T e, @Fn<T, T> inv) : @Prop = monoid(T, f, e) && inverse(T, f, e, inv);
@def abelian_group(@Type T, @Fn<T, T, T> f, T e, @Fn<T, T> inv) : @Prop = group(T, f, e, inv) && commutative(T, f);
@def semiring(@Type T, @Fn<T, T, T> add, @Fn<T, T, T> mul, T zero, T one)
    : @Prop = commutative_monoid(T, add, zero) && monoid(T, mul, one) && distributive(T, mul, add) &&
              absorbing(T, mul, zero);
@def ring(@Type T, @Fn<T, T, T> add, @Fn<T, T, T> mul, @Fn<T, T> neg, T zero, T one)
    : @Prop = abelian_group(T, add, zero, neg) && monoid(T, mul, one) && distributive(T, mul, add);
@def lattice(@Type T, @Fn<T, T, T> meet, @Fn<T, T, T> join)
    : @Prop = semigroup(T, meet) && commutative(T, meet) && semigroup(T, join) && commutative(T, join) &&
              absorptive(T, meet, join);
@def bounded_lattice(@Type T, @Fn<T, T, T> meet, @Fn<T, T, T> join, T bottom, T top)
    : @Prop = lattice(T, meet, join) && identity(T, join, bottom) && identity(T, meet, top);
@def distributive_lattice(@Type T, @Fn<T, T, T> meet, @Fn<T, T, T> join)
    : @Prop = lattice(T, meet, join) && distributive(T, meet, join);
@def boolean_algebra(@Type T, @Fn<T, T, T> meet, @Fn<T, T, T> join, @Fn<T, T> complement, T bottom, T top)
    : @Prop = bounded_lattice(T, meet, join, bottom, top) && distributive(T, meet, join) && forall(T a) {
          meet(a, complement(a)) == bottom && join(a, complement(a)) == top
      };
// A field: a commutative ring with distinct zero and one in which every
// value other than zero has an inverse. The inverse is a total operation
// whose value at zero no Law reads.
@def nonzero_inverse(@Type T, @Fn<T, T, T> mul, @Fn<T, T> inv, T zero, T one)
    : @Prop = forall(T a) {
          !(a == zero) ==> mul(a, inv(a)) == one
      };
@def field(@Type T, @Fn<T, T, T> add, @Fn<T, T, T> mul, @Fn<T, T> neg, @Fn<T, T> inv, T zero, T one)
    : @Prop = ring(T, add, mul, neg, zero, one) && commutative(T, mul) && !(zero == one) &&
              nonzero_inverse(T, mul, inv, zero, one);

@def reflexive(@Type T, @Fn<T, T, @Prop> r) : @Prop = forall(T a) { r(a, a) };
@def symmetric(@Type T, @Fn<T, T, @Prop> r) : @Prop = forall(T a, T b) { r(a, b) ==> r(b, a) };
@def transitive(@Type T, @Fn<T, T, @Prop> r) : @Prop = forall(T a, T b, T c) { r(a, b) && r(b, c) ==> r(a, c) };
@def antisymmetric(@Type T, @Fn<T, T, @Prop> r) : @Prop = forall(T a, T b) { r(a, b) && r(b, a) ==> a == b };
@def connected(@Type T, @Fn<T, T, @Prop> r) : @Prop = forall(T a, T b) { r(a, b) || r(b, a) };
@def preorder(@Type T, @Fn<T, T, @Prop> r) : @Prop = reflexive(T, r) && transitive(T, r);
@def partial_order(@Type T, @Fn<T, T, @Prop> r) : @Prop = preorder(T, r) && antisymmetric(T, r);
@def total_order(@Type T, @Fn<T, T, @Prop> r) : @Prop = partial_order(T, r) && connected(T, r);
@def equivalence(@Type T, @Fn<T, T, @Prop> r) : @Prop = reflexive(T, r) && symmetric(T, r) && transitive(T, r);
// Bounds in an order: a join is a least upper bound, a meet is a join of the
// converse order, and the greatest element is the least of the converse.
@def upper_bound(@Type T, @Fn<T, T, @Prop> r, @Fn<T, T, T> j)
    : @Prop = forall(T a, T b) {
          r(a, j(a, b)) && r(b, j(a, b))
      };
@def least_upper_bound(@Type T, @Fn<T, T, @Prop> r, @Fn<T, T, T> j)
    : @Prop = forall(T a, T b, T c) {
          r(a, c) && r(b, c) ==> r(j(a, b), c)
      };
@def join_of(@Type T, @Fn<T, T, @Prop> r, @Fn<T, T, T> j) : @Prop = upper_bound(T, r, j) && least_upper_bound(T, r, j);
@def meet_of(@Type T, @Fn<T, T, @Prop> r, @Fn<T, T, T> m) : @Prop = join_of(T, lambda(T a, T b){r(b, a)}, m);
@def least(@Type T, @Fn<T, T, @Prop> r, T e) : @Prop = forall(T a) { r(e, a) };
@def greatest(@Type T, @Fn<T, T, @Prop> r, T e) : @Prop = least(T, lambda(T a, T b){r(b, a)}, e);
// An ordered ring: a ring with a total order that addition preserves and in
// which a product of nonnegative values is nonnegative.
@def monotone_addition(@Type T, @Fn<T, T, T> add, @Fn<T, T, @Prop> le)
    : @Prop = forall(T a, T b, T c) {
          le(a, b) ==> le(add(a, c), add(b, c))
      };
@def nonnegative_product(@Type T, @Fn<T, T, T> mul, T zero, @Fn<T, T, @Prop> le)
    : @Prop = forall(T a, T b) {
          le(zero, a) && le(zero, b) ==> le(zero, mul(a, b))
      };
@def ordered_ring(@Type T, @Fn<T, T, T> add, @Fn<T, T, T> mul, @Fn<T, T> neg, T zero, T one, @Fn<T, T, @Prop> le)
    : @Prop = ring(T, add, mul, neg, zero, one) && total_order(T, le) && monotone_addition(T, add, le) &&
              nonnegative_product(T, mul, zero, le);

law semigroup_reassociate(@Type T, @Fn<T, T, T> f, T a, T b, T c, T d)
    expects (s : semigroup(T, f))
    proves (f(f(f(a, b), c), d) == f(a, f(b, f(c, d))));
law monoid_identity_unique(@Type T, @Fn<T, T, T> f, T e, T u)
    expects (i : identity(T, f, e), j : identity(T, f, u))
    proves (e == u);
law commutative_monoid_swap(@Type T, @Fn<T, T, T> f, T e, T a, T b, T c, T d)
    expects (m : commutative_monoid(T, f, e))
    proves (f(f(a, b), f(c, d)) == f(f(a, c), f(b, d)))
{
    let s1 : f(f(a,b),f(c,d))==f(a,f(b,f(c,d))) = {
    }
    let s2 : f(b,f(c,d))==f(f(b,c),d) = {
    }
    let s3 : f(b,c)==f(c,b) = {
    }
    let s4 : f(f(c,b),d)==f(c,f(b,d)) = {
    }
    let s5 : f(a,f(c,f(b,d)))==f(f(a,c),f(b,d)) = {
    }
}
law group_cancel_left(@Type T, @Fn<T, T, T> f, T e, @Fn<T, T> inv, T a, T b, T c)
    expects (g : group(T, f, e, inv), h : f(a, b) == f(a, c))
    proves (b == c)
{
    let s1 : f(inv(a),f(a,b))==f(inv(a),f(a,c)) = {
    }
    let s2 : f(f(inv(a),a),b)==f(inv(a),f(a,b)) = {
    }
    let s3 : f(f(inv(a),a),c)==f(inv(a),f(a,c)) = {
    }
    let s4 : f(inv(a),a)==e = {
    }
    let s5 : f(e,b)==b = {
    }
    let s6 : f(e,c)==c = {
    }
}
law group_cancel_right(@Type T, @Fn<T, T, T> f, T e, @Fn<T, T> inv, T a, T b, T c)
    expects (g : group(T, f, e, inv), h : f(b, a) == f(c, a))
    proves (b == c)
{
    let s1 : f(f(b,a),inv(a))==f(f(c,a),inv(a)) = {
    }
    let s2 : f(f(b,a),inv(a))==f(b,f(a,inv(a))) = {
    }
    let s3 : f(f(c,a),inv(a))==f(c,f(a,inv(a))) = {
    }
    let s4 : f(a,inv(a))==e = {
    }
    let s5 : f(b,e)==b = {
    }
    let s6 : f(c,e)==c = {
    }
}
law group_inverse_unique(@Type T, @Fn<T, T, T> f, T e, @Fn<T, T> inv, T a, T b)
    expects (g : group(T, f, e, inv), h : f(a, b) == e)
    proves (b == inv(a))
{
    let s1 : f(a,inv(a))==e = {
    }
    let s2 : f(a,b)==f(a,inv(a)) = {
    }
    exact group_cancel_left(T, f, e, inv, a, b, inv(a));
}
law group_inverse_involutive(@Type T, @Fn<T, T, T> f, T e, @Fn<T, T> inv, T a)
    expects (g : group(T, f, e, inv))
    proves (inv(inv(a)) == a)
{
    let s1 : f(inv(a),a)==e = {
    }
    let s2 : a==inv(inv(a)) = {
        exact group_inverse_unique(T,f,e,inv,inv(a),a);
    }
}
law group_inverse_identity(@Type T, @Fn<T, T, T> f, T e, @Fn<T, T> inv)
    expects (g : group(T, f, e, inv))
    proves (inv(e) == e)
{
    let s1 : f(e,e)==e = {
    }
    let s2 : e==inv(e) = {
        exact group_inverse_unique(T,f,e,inv,e,e);
    }
}
law group_inverse_product(@Type T, @Fn<T, T, T> f, T e, @Fn<T, T> inv, T a, T b)
    expects (g : group(T, f, e, inv))
    proves (inv(f(a, b)) == f(inv(b), inv(a)))
{
    let s1 : f(f(a,b),f(inv(b),inv(a)))==f(a,f(b,f(inv(b),inv(a)))) = {
    }
    let s2 : f(b,f(inv(b),inv(a)))==f(f(b,inv(b)),inv(a)) = {
    }
    let s3 : f(b,inv(b))==e = {
    }
    let s4 : f(e,inv(a))==inv(a) = {
    }
    let s5 : f(a,inv(a))==e = {
    }
    let s6 : f(f(a,b),f(inv(b),inv(a)))==e = {
    }
    let s7 : f(inv(b),inv(a))==inv(f(a,b)) = {
        exact group_inverse_unique(T,f,e,inv,f(a,b),f(inv(b),inv(a)));
    }
}
law group_solve_left(@Type T, @Fn<T, T, T> f, T e, @Fn<T, T> inv, T a, T b, T x)
    expects (g : group(T, f, e, inv), h : f(a, x) == b)
    proves (x == f(inv(a), b))
{
    let s1 : f(inv(a),f(a,x))==f(f(inv(a),a),x) = {
    }
    let s2 : f(inv(a),a)==e = {
    }
    let s3 : f(e,x)==x = {
    }
}
// A ring Law owes only the additive group and distributivity it uses.
law ring_zero_absorbing(@Type T, @Fn<T, T, T> add, @Fn<T, T, T> mul, @Fn<T, T> neg, T zero, T a)
    expects (g : group(T, add, zero, neg), d : distributive(T, mul, add))
    proves (mul(a, zero) == zero && mul(zero, a) == zero)
{
    let s1 : add(zero,zero)==zero = {
    }
    let s2 : mul(a,add(zero,zero))==add(mul(a,zero),mul(a,zero)) = {
    }
    let s3 : mul(a,add(zero,zero))==mul(a,zero) = {
    }
    let s4 : add(mul(a,zero),zero)==mul(a,zero) = {
    }
    let s5 : add(mul(a,zero),mul(a,zero))==add(mul(a,zero),zero) = {
    }
    let s6 : mul(a,zero)==zero = {
        exact group_cancel_left(T,add,zero,neg,mul(a,zero),mul(a,zero),zero);
    }
    let t2 : mul(add(zero,zero),a)==add(mul(zero,a),mul(zero,a)) = {
    }
    let t3 : mul(add(zero,zero),a)==mul(zero,a) = {
    }
    let t4 : add(mul(zero,a),zero)==mul(zero,a) = {
    }
    let t5 : add(mul(zero,a),mul(zero,a))==add(mul(zero,a),zero) = {
    }
    let t6 : mul(zero,a)==zero = {
        exact group_cancel_left(T,add,zero,neg,mul(zero,a),mul(zero,a),zero);
    }
}
law ring_negate_left(@Type T, @Fn<T, T, T> add, @Fn<T, T, T> mul, @Fn<T, T> neg, T zero, T a, T b)
    expects (g : group(T, add, zero, neg), d : distributive(T, mul, add))
    proves (mul(neg(a), b) == neg(mul(a, b)))
{
    let s1 : add(mul(a,b),mul(neg(a),b))==mul(add(a,neg(a)),b) = {
    }
    let s2 : add(a,neg(a))==zero = {
    }
    let s3 : mul(b,zero)==zero && mul(zero,b)==zero = {
        exact ring_zero_absorbing(T,add,mul,neg,zero,b);
    }
    let s4 : add(mul(a,b),mul(neg(a),b))==zero = {
    }
    exact group_inverse_unique(T, add, zero, neg, mul(a, b), mul(neg(a), b));
}
law ring_negate_right(@Type T, @Fn<T, T, T> add, @Fn<T, T, T> mul, @Fn<T, T> neg, T zero, T a, T b)
    expects (g : group(T, add, zero, neg), d : distributive(T, mul, add))
    proves (mul(a, neg(b)) == neg(mul(a, b)))
{
    let s1 : add(mul(a,b),mul(a,neg(b)))==mul(a,add(b,neg(b))) = {
    }
    let s2 : add(b,neg(b))==zero = {
    }
    let s3 : mul(a,zero)==zero && mul(zero,a)==zero = {
        exact ring_zero_absorbing(T,add,mul,neg,zero,a);
    }
    let s4 : add(mul(a,b),mul(a,neg(b)))==zero = {
    }
    exact group_inverse_unique(T, add, zero, neg, mul(a, b), mul(a, neg(b)));
}
law ring_negate_both(@Type T, @Fn<T, T, T> add, @Fn<T, T, T> mul, @Fn<T, T> neg, T zero, T a, T b)
    expects (g : group(T, add, zero, neg), d : distributive(T, mul, add))
    proves (mul(neg(a), neg(b)) == mul(a, b))
{
    let s1 : mul(neg(a),neg(b))==neg(mul(a,neg(b))) = {
        exact ring_negate_left(T,add,mul,neg,zero,a,neg(b));
    }
    let s2 : mul(a,neg(b))==neg(mul(a,b)) = {
        exact ring_negate_right(T,add,mul,neg,zero,a,b);
    }
    let s3 : neg(neg(mul(a,b)))==mul(a,b) = {
        exact group_inverse_involutive(T,add,zero,neg,mul(a,b));
    }
}
law ring_is_semiring(@Type T, @Fn<T, T, T> add, @Fn<T, T, T> mul, @Fn<T, T> neg, T zero, T one)
    expects (r : ring(T, add, mul, neg, zero, one))
    proves (semiring(T, add, mul, zero, one))
{
    let g : group(T,add,zero,neg) = {
    }
    let d : distributive(T,mul,add) = {
    }
    let z : forall(T a){mul(zero,a)==zero && mul(a,zero)==zero} = {
        let w : mul(a,zero)==zero && mul(zero,a)==zero = {
            exact ring_zero_absorbing(T,add,mul,neg,zero,a);
        }
    }
}

// Fields: each Law owes only the parts of a field its proof uses.
law field_ring(@Type T, @Fn<T, T, T> add, @Fn<T, T, T> mul, @Fn<T, T> neg, @Fn<T, T> inv, T zero, T one)
    expects (f : field(T, add, mul, neg, inv, zero, one))
    proves (ring(T, add, mul, neg, zero, one));
law nonzero_inverse_at(@Type T, @Fn<T, T, T> mul, @Fn<T, T> inv, T zero, T one, T a)
    expects (v : nonzero_inverse(T, mul, inv, zero, one), a0 : !(a == zero))
    proves (mul(a, inv(a)) == one);
law field_inverse_unique(@Type T, @Fn<T, T, T> mul, @Fn<T, T> inv, T zero, T one, T a, T b)
    expects (m : monoid(T, mul, one), c : commutative(T, mul), v : nonzero_inverse(T, mul, inv, zero, one),
            a0 : !(a == zero), h : mul(a, b) == one)
    proves (b == inv(a))
{
    let s1 = nonzero_inverse_at(T, mul, inv, zero, one, a);
    let s2 : mul(inv(a),a)==one = {
    }
    let s3 : mul(mul(inv(a),a),b)==mul(inv(a),mul(a,b)) = {
    }
    let s4 : mul(one,b)==b = {
    }
    let s5 : mul(inv(a),one)==inv(a) = {
    }
}
law field_cancel(@Type T, @Fn<T, T, T> mul, @Fn<T, T> inv, T zero, T one, T a, T b, T c)
    expects (m : monoid(T, mul, one), k : commutative(T, mul), v : nonzero_inverse(T, mul, inv, zero, one),
            a0 : !(a == zero), h : mul(a, b) == mul(a, c))
    proves (b == c)
{
    let s1 = nonzero_inverse_at(T, mul, inv, zero, one, a);
    let s2 : mul(inv(a),a)==one = {
    }
    let s3 : mul(mul(inv(a),a),b)==mul(inv(a),mul(a,b)) = {
    }
    let s4 : mul(mul(inv(a),a),c)==mul(inv(a),mul(a,c)) = {
    }
    let s5 : mul(one,b)==b = {
    }
    let s6 : mul(one,c)==c = {
    }
}
law field_zero_divisor(@Type T, @Fn<T, T, T> add, @Fn<T, T, T> mul, @Fn<T, T> neg, @Fn<T, T> inv, T zero, T one, T a,
                       T b)
    expects (g : group(T, add, zero, neg), d : distributive(T, mul, add), m : monoid(T, mul, one),
            k : commutative(T, mul), v : nonzero_inverse(T, mul, inv, zero, one), a0 : !(a == zero),
            h : mul(a, b) == zero)
    proves (b == zero)
{
    let s1 : mul(a,zero)==zero && mul(zero,a)==zero = {
        exact ring_zero_absorbing(T,add,mul,neg,zero,a);
    }
    let s2 : mul(a,b)==mul(a,zero) = {
    }
    exact field_cancel(T, mul, inv, zero, one, a, b, zero);
}
law field_product_nonzero(@Type T, @Fn<T, T, T> add, @Fn<T, T, T> mul, @Fn<T, T> neg, @Fn<T, T> inv, T zero, T one, T a,
                          T b)
    expects (g : group(T, add, zero, neg), d : distributive(T, mul, add), m : monoid(T, mul, one),
            k : commutative(T, mul), v : nonzero_inverse(T, mul, inv, zero, one), a0 : !(a == zero), b0 : !(b == zero))
    proves (!(mul(a, b) == zero))
{
    let s1 : mul(a,b)==zero ==> b==zero = {
        assume h : mul(a,b)==zero;
        exact field_zero_divisor(T,add,mul,neg,inv,zero,one,a,b);
    }
}
law field_inverse_nonzero(@Type T, @Fn<T, T, T> add, @Fn<T, T, T> mul, @Fn<T, T> neg, @Fn<T, T> inv, T zero, T one, T a)
    expects (g : group(T, add, zero, neg), d : distributive(T, mul, add), v : nonzero_inverse(T, mul, inv, zero, one),
            n : !(zero == one), a0 : !(a == zero))
    proves (!(inv(a) == zero))
{
    let s1 : mul(a,zero)==zero && mul(zero,a)==zero = {
        exact ring_zero_absorbing(T,add,mul,neg,zero,a);
    }
    let s2 = nonzero_inverse_at(T, mul, inv, zero, one, a);
    let s3 : inv(a)==zero ==> zero==one = {
        assume h : inv(a)==zero;
        let u1 : mul(a,inv(a))==mul(a,zero) = {
        }
    }
}
law field_inverse_involutive(@Type T, @Fn<T, T, T> add, @Fn<T, T, T> mul, @Fn<T, T> neg, @Fn<T, T> inv, T zero, T one,
                             T a)
    expects (g : group(T, add, zero, neg), d : distributive(T, mul, add), m : monoid(T, mul, one),
            k : commutative(T, mul), v : nonzero_inverse(T, mul, inv, zero, one), n : !(zero == one), a0 : !(a == zero))
    proves (inv(inv(a)) == a)
{
    let s1 = field_inverse_nonzero(T, add, mul, neg, inv, zero, one, a);
    let s2 = nonzero_inverse_at(T, mul, inv, zero, one, a);
    let s3 : mul(inv(a),a)==one = {
    }
    let s4 : a==inv(inv(a)) = {
        exact field_inverse_unique(T,mul,inv,zero,one,inv(a),a);
    }
}
law field_inverse_product(@Type T, @Fn<T, T, T> add, @Fn<T, T, T> mul, @Fn<T, T> neg, @Fn<T, T> inv, T zero, T one, T a,
                          T b)
    expects (g : group(T, add, zero, neg), d : distributive(T, mul, add), m : monoid(T, mul, one),
            k : commutative(T, mul), v : nonzero_inverse(T, mul, inv, zero, one), a0 : !(a == zero), b0 : !(b == zero))
    proves (inv(mul(a, b)) == mul(inv(a), inv(b)))
{
    let p = field_product_nonzero(T, add, mul, neg, inv, zero, one, a, b);
    let cm : commutative_monoid(T,mul,one) = {
    }
    let s1 : mul(mul(a,b),mul(inv(a),inv(b)))==mul(mul(a,inv(a)),mul(b,inv(b))) = {
        exact commutative_monoid_swap(T,mul,one,a,b,inv(a),inv(b));
    }
    let s2 = nonzero_inverse_at(T, mul, inv, zero, one, a);
    let s3 = nonzero_inverse_at(T, mul, inv, zero, one, b);
    let s4 : mul(one,one)==one = {
    }
    let s5 : mul(mul(a,inv(a)),mul(b,inv(b)))==mul(one,one) = {
    }
    let s6 : mul(mul(a,b),mul(inv(a),inv(b)))==one = {
    }
    let s7 : mul(inv(a),inv(b))==inv(mul(a,b)) = {
        exact field_inverse_unique(T,mul,inv,zero,one,mul(a,b),mul(inv(a),inv(b)));
    }
}

// Ordered rings: a square is nonnegative, hence so is one; sums of
// nonnegative values are nonnegative, negation reverses the order and a
// nonnegative factor preserves it. Each Law owes only the parts of an ordered
// ring its proof uses.
law ordered_square_nonnegative(@Type T, @Fn<T, T, T> add, @Fn<T, T, T> mul, @Fn<T, T> neg, T zero, @Fn<T, T, @Prop> le,
                               T a)
    expects (g : group(T, add, zero, neg), d : distributive(T, mul, add), c : connected(T, le),
            o : monotone_addition(T, add, le), p : nonnegative_product(T, mul, zero, le))
    proves (le(zero, mul(a, a)))
{
    let t : le(zero,a) || le(a,zero) = {
    }
    cases t {
        alternative<0> => {
            assume u : le(zero,a);
        }

        alternative<1> => {
            assume q : le(a,zero);
            let u1 : le(add(a,neg(a)),add(zero,neg(a))) = {
            }
            let u2 : add(a,neg(a))==zero = {
            }
            let u3 : add(zero,neg(a))==neg(a) = {
            }
            let u4 : le(zero,neg(a)) = {
            }
            let u5 : le(zero,mul(neg(a),neg(a))) = {
            }
            let u6 : mul(neg(a),neg(a))==mul(a,a) = {
                exact ring_negate_both(T,add,mul,neg,zero,a,a);
            }
        }
    }
}
law ordered_one_nonnegative(@Type T, @Fn<T, T, T> add, @Fn<T, T, T> mul, @Fn<T, T> neg, T zero, T one,
                            @Fn<T, T, @Prop> le)
    expects (g : group(T, add, zero, neg), d : distributive(T, mul, add), m : monoid(T, mul, one), c : connected(T, le),
            o : monotone_addition(T, add, le), p : nonnegative_product(T, mul, zero, le))
    proves (le(zero, one))
{
    let s1 = ordered_square_nonnegative(T, add, mul, neg, zero, le, one);
    let s2 : mul(one,one)==one = {
    }
}
law ordered_add_nonnegative(@Type T, @Fn<T, T, T> add, T zero, @Fn<T, T, @Prop> le, T a, T b)
    expects (i : identity(T, add, zero), t : transitive(T, le), o : monotone_addition(T, add, le), x : le(zero, a),
            y : le(zero, b))
    proves (le(zero, add(a, b)))
{
    let s1 : le(add(zero,b),add(a,b)) = {
    }
    let s2 : add(zero,b)==b = {
    }
    let s3 : le(b,add(a,b)) = {
    }
}
law ordered_negate_reverses(@Type T, @Fn<T, T, T> add, T zero, @Fn<T, T> neg, @Fn<T, T, @Prop> le, T a, T b)
    expects (g : abelian_group(T, add, zero, neg), o : monotone_addition(T, add, le), h : le(a, b))
    proves (le(neg(b), neg(a)))
{
    let s1 : le(add(a,add(neg(a),neg(b))),add(b,add(neg(a),neg(b)))) = {
    }
    let s2 : add(a,add(neg(a),neg(b)))==add(add(a,neg(a)),neg(b)) = {
    }
    let s3 : add(a,neg(a))==zero = {
    }
    let s4 : add(zero,neg(b))==neg(b) = {
    }
    let s5 : add(b,add(neg(a),neg(b)))==add(neg(a),add(b,neg(b))) = {
    }
    let s6 : add(b,neg(b))==zero = {
    }
    let s7 : add(neg(a),zero)==neg(a) = {
    }
    let s8 : add(a,add(neg(a),neg(b)))==neg(b) = {
    }
    let s9 : add(b,add(neg(a),neg(b)))==neg(a) = {
    }
}
law ordered_multiply_nonnegative(@Type T, @Fn<T, T, T> add, @Fn<T, T, T> mul, @Fn<T, T> neg, T zero,
                                 @Fn<T, T, @Prop> le, T a, T b, T c)
    expects (g : group(T, add, zero, neg), d : distributive(T, mul, add), o : monotone_addition(T, add, le),
            p : nonnegative_product(T, mul, zero, le), h : le(a, b), k : le(zero, c))
    proves (le(mul(a, c), mul(b, c)))
{
    let s1 : le(add(a,neg(a)),add(b,neg(a))) = {
    }
    let s2 : add(a,neg(a))==zero = {
    }
    let s3 : le(zero,add(b,neg(a))) = {
    }
    let s4 : le(zero,mul(add(b,neg(a)),c)) = {
    }
    let s5 : mul(add(b,neg(a)),c)==add(mul(b,c),mul(neg(a),c)) = {
    }
    let s6 : mul(neg(a),c)==neg(mul(a,c)) = {
        exact ring_negate_left(T,add,mul,neg,zero,a,c);
    }
    let s7 : le(zero,add(mul(b,c),neg(mul(a,c)))) = {
    }
    let s8 : le(add(zero,mul(a,c)),add(add(mul(b,c),neg(mul(a,c))),mul(a,c))) = {
    }
    let s9 : add(zero,mul(a,c))==mul(a,c) = {
    }
    let s10 : add(add(mul(b,c),neg(mul(a,c))),mul(a,c))==add(mul(b,c),add(neg(mul(a,c)),mul(a,c))) = {
    }
    let s11 : add(neg(mul(a,c)),mul(a,c))==zero = {
    }
    let s12 : add(mul(b,c),zero)==mul(b,c) = {
    }
    let s13 : add(add(mul(b,c),neg(mul(a,c))),mul(a,c))==mul(b,c) = {
    }
}
law lattice_idempotent(@Type T, @Fn<T, T, T> meet, @Fn<T, T, T> join, T a)
    expects (l : lattice(T, meet, join))
    proves (meet(a, a) == a && join(a, a) == a)
{
    let s1 : join(a,meet(a,a))==a = {
    }
    let s2 : meet(a,join(a,meet(a,a)))==a = {
    }
    let s3 : meet(a,a)==a = {
    }
    let t1 : meet(a,join(a,a))==a = {
    }
    let t2 : join(a,meet(a,join(a,a)))==a = {
    }
    let t3 : join(a,a)==a = {
    }
}
law lattice_consistent(@Type T, @Fn<T, T, T> meet, @Fn<T, T, T> join, T a, T b)
    expects (l : lattice(T, meet, join))
    proves (meet(a, b) == a <==> join(a, b) == b)
{
    let s1 : meet(a,b)==a ==> join(a,b)==b = {
        assume h : meet(a,b)==a;
        let u1 : join(a,b)==join(meet(a,b),b) = {
        }
        let u2 : join(meet(a,b),b)==join(b,meet(b,a)) = {
        }
        let u3 : join(b,meet(b,a))==b = {
        }
    }
    let s2 : join(a,b)==b ==> meet(a,b)==a = {
        assume h : join(a,b)==b;
        let v1 : meet(a,b)==meet(a,join(a,b)) = {
        }
        let v2 : meet(a,join(a,b))==a = {
        }
    }
}
law lattice_bounds(@Type T, @Fn<T, T, T> meet, @Fn<T, T, T> join, T bottom, T top, T a)
    expects (l : bounded_lattice(T, meet, join, bottom, top))
    proves (meet(a, bottom) == bottom && join(a, top) == top)
{
    let s1 : join(bottom,a)==a = {
    }
    let s2 : meet(bottom,join(bottom,a))==bottom = {
    }
    let s3 : meet(bottom,a)==bottom = {
    }
    let s4 : meet(a,bottom)==bottom = {
    }
    let t1 : meet(top,a)==a = {
    }
    let t2 : join(top,meet(top,a))==top = {
    }
    let t3 : join(top,a)==top = {
    }
    let t4 : join(a,top)==top = {
    }
}
law boolean_complement_unique(@Type T, @Fn<T, T, T> meet, @Fn<T, T, T> join, @Fn<T, T> complement, T bottom, T top, T a,
                              T x)
    expects (b : boolean_algebra(T, meet, join, complement, bottom, top),
                                           m : meet(a, x) == bottom, j : join(a, x) == top)
    proves (x == complement(a))
{
    let s1 : x==meet(x,top) = {
    }
    let s2 : join(a,complement(a))==top = {
    }
    let s3 : meet(x,join(a,complement(a)))==join(meet(x,a),meet(x,complement(a))) = {
    }
    let s4 : meet(x,a)==bottom = {
    }
    let s5 : join(bottom,meet(x,complement(a)))==meet(x,complement(a)) = {
    }
    let s6 : x==meet(x,complement(a)) = {
    }
    let t1 : complement(a)==meet(complement(a),top) = {
    }
    let t2 : meet(complement(a),top)==meet(complement(a),join(a,x)) = {
    }
    let t3 : meet(complement(a),join(a,x))==join(meet(complement(a),a),meet(complement(a),x)) = {
    }
    let t4 : meet(complement(a),a)==bottom = {
    }
    let t5 : join(meet(complement(a),a),meet(complement(a),x))==join(bottom,meet(complement(a),x)) = {
    }
    let t6 : join(bottom,meet(complement(a),x))==meet(complement(a),x) = {
    }
    let t7 : complement(a)==meet(complement(a),x) = {
    }
    let t8 : meet(complement(a),x)==meet(x,complement(a)) = {
    }
}
law boolean_distributive_lattice(@Type T, @Fn<T, T, T> meet, @Fn<T, T, T> join, @Fn<T, T> complement, T bottom, T top)
    expects (b : boolean_algebra(T, meet, join, complement, bottom, top))
    proves (distributive_lattice(T, meet, join));
law boolean_complement_involutive(@Type T, @Fn<T, T, T> meet, @Fn<T, T, T> join, @Fn<T, T> complement, T bottom, T top,
                                  T a)
    expects (b : boolean_algebra(T, meet, join, complement, bottom, top))
    proves (complement(complement(a)) == a)
{
    let s1 : meet(complement(a),a)==bottom = {
    }
    let s2 : join(complement(a),a)==top = {
    }
    let s3 : a==complement(complement(a)) = {
        exact boolean_complement_unique(T,meet,join,complement,bottom,top,complement(a),a);
    }
}
law partial_order_equal(@Type T, @Fn<T, T, @Prop> r, T a, T b)
    expects (p : partial_order(T, r))
    proves (r(a, b) && r(b, a) <==> a == b)
{
    let s1 : r(a,b) && r(b,a) ==> a==b = {
    }
    let s2 : a==b ==> r(a,b) && r(b,a) = {
        assume h : a==b;
        let u1 : r(a,a) = {
        }
        let u2 : r(a,b) = {
        }
        let u3 : r(b,a) = {
        }
    }
}
law total_order_flip(@Type T, @Fn<T, T, @Prop> r, T a, T b)
    expects (t : total_order(T, r))
    proves (!r(a, b) ==> r(b, a))
{
    assume h : !r(a,b);
    let c : r(a,b) || r(b,a) = {
    }
}
law equivalence_related(@Type T, @Fn<T, T, @Prop> r, T a, T b, T c)
    expects (e : equivalence(T, r), h : r(a, b))
    proves (r(a, c) <==> r(b, c));
law lattice_order(@Type T, @Fn<T, T, T> meet, @Fn<T, T, T> join)
    expects (l : lattice(T, meet, join))
    proves (partial_order(T, lambda(T a, T b){meet(a, b) == a}))
{
    let refl : forall(T a){meet(a,a)==a} = {
        let i : meet(a,a)==a && join(a,a)==a = {
            exact lattice_idempotent(T,meet,join,a);
        }
    }
    let trans : forall(T a,T b,T c){meet(a,b)==a && meet(b,c)==b ==> meet(a,c)==a} = {
        assume h : meet(a,b)==a && meet(b,c)==b;
        let u1 : meet(a,c)==meet(meet(a,b),c) = {
        }
        let u2 : meet(meet(a,b),c)==meet(a,meet(b,c)) = {
        }
        let u3 : meet(a,meet(b,c))==meet(a,b) = {
        }
    }
    let anti : forall(T a,T b){meet(a,b)==a && meet(b,a)==b ==> a==b} = {
        assume h : meet(a,b)==a && meet(b,a)==b;
        let v1 : meet(a,b)==meet(b,a) = {
        }
    }
}

// The lattice of an order: its join and meet are proven associative,
// commutative and absorptive once, from the order and the bound properties.
law order_antisymmetric(@Type T, @Fn<T, T, @Prop> r, T a, T b)
    expects (p : partial_order(T, r), x : r(a, b), y : r(b, a))
    proves (a == b);
law order_transitive(@Type T, @Fn<T, T, @Prop> r, T a, T b, T c)
    expects (p : preorder(T, r), x : r(a, b), y : r(b, c))
    proves (r(a, c));
law order_dual(@Type T, @Fn<T, T, @Prop> r)
    expects (p : partial_order(T, r))
    proves (partial_order(T, lambda(T a, T b){r(b, a)}));
law join_bound(@Type T, @Fn<T, T, @Prop> r, @Fn<T, T, T> j, T a, T b, T c)
    expects (h : join_of(T, r, j))
    proves (r(a, j(a, b)) && r(b, j(a, b)) && (r(a, c) && r(b, c) ==> r(j(a, b), c)));
law meet_bound(@Type T, @Fn<T, T, @Prop> r, @Fn<T, T, T> m, T a, T b, T c)
    expects (h : meet_of(T, r, m))
    proves (r(m(a, b), a) && r(m(a, b), b) && (r(c, a) && r(c, b) ==> r(c, m(a, b))));
law join_order(@Type T, @Fn<T, T, @Prop> r, @Fn<T, T, T> j, T a, T b)
    expects (p : partial_order(T, r), h : join_of(T, r, j))
    proves (r(a, b) <==> j(a, b) == b)
{
    let s1 = join_bound(T, r, j, a, b, b);
    let s2 : r(a,b) ==> j(a,b)==b = {
        assume x : r(a,b);
        let u1 : r(b,b) = {
        }
        let u2 : r(j(a,b),b) = {
        }
        exact order_antisymmetric(T,r,j(a,b),b);
    }
    let s3 : j(a,b)==b ==> r(a,b) = {
        assume y : j(a,b)==b;
        let v1 : r(a,j(a,b)) = {
        }
    }
}
law join_commutative(@Type T, @Fn<T, T, @Prop> r, @Fn<T, T, T> j, T a, T b)
    expects (p : partial_order(T, r), h : join_of(T, r, j))
    proves (j(a, b) == j(b, a))
{
    let s1 = join_bound(T, r, j, a, b, j(b, a));
    let s2 = join_bound(T, r, j, b, a, j(a, b));
    let s3 : r(j(a,b),j(b,a)) = {
    }
    let s4 : r(j(b,a),j(a,b)) = {
    }
    exact order_antisymmetric(T, r, j(a, b), j(b, a));
}
law join_associative(@Type T, @Fn<T, T, @Prop> r, @Fn<T, T, T> j, T a, T b, T c)
    expects (p : partial_order(T, r), h : join_of(T, r, j))
    proves (j(j(a, b), c) == j(a, j(b, c)))
{
    let ab = join_bound(T, r, j, a, b, j(a, j(b, c)));
    let bc = join_bound(T, r, j, b, c, j(j(a, b), c));
    let l = join_bound(T, r, j, j(a, b), c, j(a, j(b, c)));
    let k = join_bound(T, r, j, a, j(b, c), j(j(a, b), c));
    let s1 : r(b,j(a,j(b,c))) = {
        exact order_transitive(T,r,b,j(b,c),j(a,j(b,c)));
    }
    let s2 : r(c,j(a,j(b,c))) = {
        exact order_transitive(T,r,c,j(b,c),j(a,j(b,c)));
    }
    let s3 : r(j(a,b),j(a,j(b,c))) = {
    }
    let s4 : r(j(j(a,b),c),j(a,j(b,c))) = {
    }
    let t1 : r(a,j(j(a,b),c)) = {
        exact order_transitive(T,r,a,j(a,b),j(j(a,b),c));
    }
    let t2 : r(b,j(j(a,b),c)) = {
        exact order_transitive(T,r,b,j(a,b),j(j(a,b),c));
    }
    let t3 : r(j(b,c),j(j(a,b),c)) = {
    }
    let t4 : r(j(a,j(b,c)),j(j(a,b),c)) = {
    }
    exact order_antisymmetric(T, r, j(j(a, b), c), j(a, j(b, c)));
}
law join_least_identity(@Type T, @Fn<T, T, @Prop> r, @Fn<T, T, T> j, T e, T a)
    expects (p : partial_order(T, r), h : join_of(T, r, j), z : least(T, r, e))
    proves (j(e, a) == a && j(a, e) == a)
{
    let s1 = join_bound(T, r, j, e, a, a);
    let s2 : r(e,a) = {
    }
    let s3 : r(a,a) = {
    }
    let s4 : r(j(e,a),a) = {
    }
    let s5 : j(e,a)==a = {
        exact order_antisymmetric(T,r,j(e,a),a);
    }
    let s6 : j(a,e)==j(e,a) = {
        exact join_commutative(T,r,j,a,e);
    }
}
law meet_commutative(@Type T, @Fn<T, T, @Prop> r, @Fn<T, T, T> m, T a, T b)
    expects (p : partial_order(T, r), h : meet_of(T, r, m))
    proves (m(a, b) == m(b, a))
{
    let d = order_dual(T, r);
    exact join_commutative(T, lambda(T x, T y){r(y, x)}, m, a, b);
}
law meet_associative(@Type T, @Fn<T, T, @Prop> r, @Fn<T, T, T> m, T a, T b, T c)
    expects (p : partial_order(T, r), h : meet_of(T, r, m))
    proves (m(m(a, b), c) == m(a, m(b, c)))
{
    let d = order_dual(T, r);
    exact join_associative(T, lambda(T x, T y){r(y, x)}, m, a, b, c);
}
law meet_greatest_identity(@Type T, @Fn<T, T, @Prop> r, @Fn<T, T, T> m, T e, T a)
    expects (p : partial_order(T, r), h : meet_of(T, r, m), z : greatest(T, r, e))
    proves (m(e, a) == a && m(a, e) == a)
{
    let d = order_dual(T, r);
    exact join_least_identity(T, lambda(T x, T y){r(y, x)}, m, e, a);
}
law order_absorptive(@Type T, @Fn<T, T, @Prop> r, @Fn<T, T, T> m, @Fn<T, T, T> j, T a, T b)
    expects (p : partial_order(T, r), h : join_of(T, r, j), g : meet_of(T, r, m))
    proves (m(a, j(a, b)) == a && j(a, m(a, b)) == a)
{
    let s0 : r(a,a) = {
    }
    let s1 = join_bound(T, r, j, a, b, a);
    let s2 = meet_bound(T, r, m, a, j(a, b), a);
    let s3 : r(a,m(a,j(a,b))) = {
    }
    let s4 : m(a,j(a,b))==a = {
        exact order_antisymmetric(T,r,m(a,j(a,b)),a);
    }
    let t1 = meet_bound(T, r, m, a, b, a);
    let t2 = join_bound(T, r, j, a, m(a, b), a);
    let t3 : r(j(a,m(a,b)),a) = {
    }
    let t4 : j(a,m(a,b))==a = {
        exact order_antisymmetric(T,r,j(a,m(a,b)),a);
    }
}
law order_lattice(@Type T, @Fn<T, T, @Prop> r, @Fn<T, T, T> m, @Fn<T, T, T> j)
    expects (p : partial_order(T, r), h : join_of(T, r, j), g : meet_of(T, r, m))
    proves (lattice(T, m, j))
{
    let ma : forall(T a,T b,T c){m(m(a,b),c)==m(a,m(b,c))} = {
        let w = meet_associative(T,r,m,a,b,c);
    }
    let mc : forall(T a,T b){m(a,b)==m(b,a)} = {
        let w = meet_commutative(T,r,m,a,b);
    }
    let ja : forall(T a,T b,T c){j(j(a,b),c)==j(a,j(b,c))} = {
        let w = join_associative(T,r,j,a,b,c);
    }
    let jc : forall(T a,T b){j(a,b)==j(b,a)} = {
        let w = join_commutative(T,r,j,a,b);
    }
    let ab : forall(T a,T b){m(a,j(a,b))==a && j(a,m(a,b))==a} = {
        let w = order_absorptive(T,r,m,j,a,b);
    }
}
law order_join_monoid(@Type T, @Fn<T, T, @Prop> r, @Fn<T, T, T> j, T e)
    expects (p : partial_order(T, r), h : join_of(T, r, j), z : least(T, r, e))
    proves (commutative_monoid(T, j, e))
{
    let ja : forall(T a,T b,T c){j(j(a,b),c)==j(a,j(b,c))} = {
        let w = join_associative(T,r,j,a,b,c);
    }
    let ji : forall(T a){j(e,a)==a && j(a,e)==a} = {
        let w = join_least_identity(T,r,j,e,a);
    }
    let jc : forall(T a,T b){j(a,b)==j(b,a)} = {
        let w = join_commutative(T,r,j,a,b);
    }
}
law order_bounded_lattice(@Type T, @Fn<T, T, @Prop> r, @Fn<T, T, T> m, @Fn<T, T, T> j, T bottom, T top)
    expects (p : partial_order(T, r), h : join_of(T, r, j), g : meet_of(T, r, m), lo : least(T, r, bottom),
            hi : greatest(T, r, top))
    proves (bounded_lattice(T, m, j, bottom, top))
{
    let l = order_lattice(T, r, m, j);
    let jb : forall(T a){j(bottom,a)==a && j(a,bottom)==a} = {
        let w = join_least_identity(T,r,j,bottom,a);
    }
    let mt : forall(T a){m(top,a)==a && m(a,top)==a} = {
        let w = meet_greatest_identity(T,r,m,top,a);
    }
}

law integer_additive_group()
    proves (abelian_group(@Z, lambda(@Z a, @Z b){a + b}, @Z(0), lambda(@Z a) { @Z(0) - a }));
law integer_multiplicative_monoid()
    proves (commutative_monoid(@Z, lambda(@Z a, @Z b){a * b}, @Z(1)));
law integer_distributive()
    proves (distributive(@Z, lambda(@Z a, @Z b){a * b}, lambda(@Z a, @Z b){a + b}));
law natural_additive_monoid()
    proves (commutative_monoid(@N, lambda(@N a, @N b){a + b}, @N(0)));
law natural_multiplicative_monoid()
    proves (commutative_monoid(@N, lambda(@N a, @N b){a * b}, @N(1)));
law natural_distributive()
    proves (distributive(@N, lambda(@N a, @N b){a * b}, lambda(@N a, @N b){a + b}));
law natural_absorbing()
    proves (absorbing(@N, lambda(@N a, @N b){a * b}, @N(0)));
law integer_total_order()
    proves (total_order(@Z, lambda(@Z a, @Z b){a <= b}));
law natural_total_order()
    proves (total_order(@N, lambda(@N a, @N b){a <= b}));
law integer_monotone_addition()
    proves (monotone_addition(@Z, lambda(@Z a, @Z b){a + b}, lambda(@Z a, @Z b){a <= b}));
law integer_nonnegative_product()
    proves (nonnegative_product(@Z, lambda(@Z a, @Z b){a * b}, @Z(0), lambda(@Z a, @Z b){a <= b}));
law integer_ordered_ring()
    proves (ordered_ring(
    @Z, lambda(@Z a, @Z b){a + b}, lambda(@Z a, @Z b){a * b}, lambda(@Z a) { @Z(0) - a }, @Z(0), @Z(1),
    lambda(@Z a, @Z b){a <= b}))
{
    let g = integer_additive_group();
    let m = integer_multiplicative_monoid();
    let d = integer_distributive();
    let t = integer_total_order();
    let o = integer_monotone_addition();
    let q = integer_nonnegative_product();
}
