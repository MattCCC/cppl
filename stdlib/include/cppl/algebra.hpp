// Abstract algebra and orders: each property and structure is a definition
// over explicit operations, and each Law is stated once over the structure
// and proven once (SPEC.md SCHEMA-001, SCHEMA-006, SCHEMA-066, SCHEMA-070).
// A Law applies to any carrier and operations by ordinary invocation; its
// structure premises are then owed at those arguments. All of it erases.
#pragma once

@def associative(@Type T,@Fn<T,T,T> f) : @Prop = forall(T a,T b,T c){f(f(a,b),c)==f(a,f(b,c))};
@def commutative(@Type T,@Fn<T,T,T> f) : @Prop = forall(T a,T b){f(a,b)==f(b,a)};
@def identity(@Type T,@Fn<T,T,T> f,T e) : @Prop = forall(T a){f(e,a)==a && f(a,e)==a};
@def inverse(@Type T,@Fn<T,T,T> f,T e,@Fn<T,T> inv) : @Prop = forall(T a){f(inv(a),a)==e && f(a,inv(a))==e};
@def absorbing(@Type T,@Fn<T,T,T> f,T z) : @Prop = forall(T a){f(z,a)==z && f(a,z)==z};
@def distributive(@Type T,@Fn<T,T,T> mul,@Fn<T,T,T> add) : @Prop =
    forall(T a,T b,T c){mul(a,add(b,c))==add(mul(a,b),mul(a,c)) && mul(add(a,b),c)==add(mul(a,c),mul(b,c))};
@def absorptive(@Type T,@Fn<T,T,T> meet,@Fn<T,T,T> join) : @Prop =
    forall(T a,T b){meet(a,join(a,b))==a && join(a,meet(a,b))==a};

@def semigroup(@Type T,@Fn<T,T,T> f) : @Prop = associative(T,f);
@def monoid(@Type T,@Fn<T,T,T> f,T e) : @Prop = semigroup(T,f) && identity(T,f,e);
@def commutative_monoid(@Type T,@Fn<T,T,T> f,T e) : @Prop = monoid(T,f,e) && commutative(T,f);
@def group(@Type T,@Fn<T,T,T> f,T e,@Fn<T,T> inv) : @Prop = monoid(T,f,e) && inverse(T,f,e,inv);
@def abelian_group(@Type T,@Fn<T,T,T> f,T e,@Fn<T,T> inv) : @Prop = group(T,f,e,inv) && commutative(T,f);
@def semiring(@Type T,@Fn<T,T,T> add,@Fn<T,T,T> mul,T zero,T one) : @Prop =
    commutative_monoid(T,add,zero) && monoid(T,mul,one) && distributive(T,mul,add) && absorbing(T,mul,zero);
@def ring(@Type T,@Fn<T,T,T> add,@Fn<T,T,T> mul,@Fn<T,T> neg,T zero,T one) : @Prop =
    abelian_group(T,add,zero,neg) && monoid(T,mul,one) && distributive(T,mul,add);
@def lattice(@Type T,@Fn<T,T,T> meet,@Fn<T,T,T> join) : @Prop =
    semigroup(T,meet) && commutative(T,meet) && semigroup(T,join) && commutative(T,join) && absorptive(T,meet,join);
@def bounded_lattice(@Type T,@Fn<T,T,T> meet,@Fn<T,T,T> join,T bottom,T top) : @Prop =
    lattice(T,meet,join) && identity(T,join,bottom) && identity(T,meet,top);
@def distributive_lattice(@Type T,@Fn<T,T,T> meet,@Fn<T,T,T> join) : @Prop =
    lattice(T,meet,join) && distributive(T,meet,join);
@def boolean_algebra(@Type T,@Fn<T,T,T> meet,@Fn<T,T,T> join,@Fn<T,T> complement,T bottom,T top) : @Prop =
    bounded_lattice(T,meet,join,bottom,top) && distributive(T,meet,join) &&
    forall(T a){meet(a,complement(a))==bottom && join(a,complement(a))==top};

@def reflexive(@Type T,@Fn<T,T,@Prop> r) : @Prop = forall(T a){r(a,a)};
@def symmetric(@Type T,@Fn<T,T,@Prop> r) : @Prop = forall(T a,T b){r(a,b) ==> r(b,a)};
@def transitive(@Type T,@Fn<T,T,@Prop> r) : @Prop = forall(T a,T b,T c){r(a,b) && r(b,c) ==> r(a,c)};
@def antisymmetric(@Type T,@Fn<T,T,@Prop> r) : @Prop = forall(T a,T b){r(a,b) && r(b,a) ==> a==b};
@def connected(@Type T,@Fn<T,T,@Prop> r) : @Prop = forall(T a,T b){r(a,b) || r(b,a)};
@def preorder(@Type T,@Fn<T,T,@Prop> r) : @Prop = reflexive(T,r) && transitive(T,r);
@def partial_order(@Type T,@Fn<T,T,@Prop> r) : @Prop = preorder(T,r) && antisymmetric(T,r);
@def total_order(@Type T,@Fn<T,T,@Prop> r) : @Prop = partial_order(T,r) && connected(T,r);
@def equivalence(@Type T,@Fn<T,T,@Prop> r) : @Prop = reflexive(T,r) && symmetric(T,r) && transitive(T,r);

law semigroup_reassociate(@Type T,@Fn<T,T,T> f,T a,T b,T c,T d)
    expects(s : semigroup(T,f)) proves(f(f(f(a,b),c),d)==f(a,f(b,f(c,d))));
law monoid_identity_unique(@Type T,@Fn<T,T,T> f,T e,T u)
    expects(i : identity(T,f,e),j : identity(T,f,u)) proves(e==u);
law commutative_monoid_swap(@Type T,@Fn<T,T,T> f,T e,T a,T b,T c,T d)
    expects(m : commutative_monoid(T,f,e)) proves(f(f(a,b),f(c,d))==f(f(a,c),f(b,d)))
{
    let s1 : f(f(a,b),f(c,d))==f(a,f(b,f(c,d))) = { }
    let s2 : f(b,f(c,d))==f(f(b,c),d) = { }
    let s3 : f(b,c)==f(c,b) = { }
    let s4 : f(f(c,b),d)==f(c,f(b,d)) = { }
    let s5 : f(a,f(c,f(b,d)))==f(f(a,c),f(b,d)) = { }
}
law group_cancel_left(@Type T,@Fn<T,T,T> f,T e,@Fn<T,T> inv,T a,T b,T c)
    expects(g : group(T,f,e,inv),h : f(a,b)==f(a,c)) proves(b==c)
{
    let s1 : f(inv(a),f(a,b))==f(inv(a),f(a,c)) = { }
    let s2 : f(f(inv(a),a),b)==f(inv(a),f(a,b)) = { }
    let s3 : f(f(inv(a),a),c)==f(inv(a),f(a,c)) = { }
    let s4 : f(inv(a),a)==e = { }
    let s5 : f(e,b)==b = { }
    let s6 : f(e,c)==c = { }
}
law group_cancel_right(@Type T,@Fn<T,T,T> f,T e,@Fn<T,T> inv,T a,T b,T c)
    expects(g : group(T,f,e,inv),h : f(b,a)==f(c,a)) proves(b==c)
{
    let s1 : f(f(b,a),inv(a))==f(f(c,a),inv(a)) = { }
    let s2 : f(f(b,a),inv(a))==f(b,f(a,inv(a))) = { }
    let s3 : f(f(c,a),inv(a))==f(c,f(a,inv(a))) = { }
    let s4 : f(a,inv(a))==e = { }
    let s5 : f(b,e)==b = { }
    let s6 : f(c,e)==c = { }
}
law group_inverse_unique(@Type T,@Fn<T,T,T> f,T e,@Fn<T,T> inv,T a,T b)
    expects(g : group(T,f,e,inv),h : f(a,b)==e) proves(b==inv(a))
{
    let s1 : f(a,inv(a))==e = { }
    let s2 : f(a,b)==f(a,inv(a)) = { }
    exact group_cancel_left(T,f,e,inv,a,b,inv(a));
}
law group_inverse_involutive(@Type T,@Fn<T,T,T> f,T e,@Fn<T,T> inv,T a)
    expects(g : group(T,f,e,inv)) proves(inv(inv(a))==a)
{
    let s1 : f(inv(a),a)==e = { }
    let s2 : a==inv(inv(a)) = { exact group_inverse_unique(T,f,e,inv,inv(a),a); }
}
law group_inverse_identity(@Type T,@Fn<T,T,T> f,T e,@Fn<T,T> inv)
    expects(g : group(T,f,e,inv)) proves(inv(e)==e)
{
    let s1 : f(e,e)==e = { }
    let s2 : e==inv(e) = { exact group_inverse_unique(T,f,e,inv,e,e); }
}
law group_inverse_product(@Type T,@Fn<T,T,T> f,T e,@Fn<T,T> inv,T a,T b)
    expects(g : group(T,f,e,inv)) proves(inv(f(a,b))==f(inv(b),inv(a)))
{
    let s1 : f(f(a,b),f(inv(b),inv(a)))==f(a,f(b,f(inv(b),inv(a)))) = { }
    let s2 : f(b,f(inv(b),inv(a)))==f(f(b,inv(b)),inv(a)) = { }
    let s3 : f(b,inv(b))==e = { }
    let s4 : f(e,inv(a))==inv(a) = { }
    let s5 : f(a,inv(a))==e = { }
    let s6 : f(f(a,b),f(inv(b),inv(a)))==e = { }
    let s7 : f(inv(b),inv(a))==inv(f(a,b)) = { exact group_inverse_unique(T,f,e,inv,f(a,b),f(inv(b),inv(a))); }
}
law group_solve_left(@Type T,@Fn<T,T,T> f,T e,@Fn<T,T> inv,T a,T b,T x)
    expects(g : group(T,f,e,inv),h : f(a,x)==b) proves(x==f(inv(a),b))
{
    let s1 : f(inv(a),f(a,x))==f(f(inv(a),a),x) = { }
    let s2 : f(inv(a),a)==e = { }
    let s3 : f(e,x)==x = { }
}
// A ring Law owes only the additive group and distributivity it uses.
law ring_zero_absorbing(@Type T,@Fn<T,T,T> add,@Fn<T,T,T> mul,@Fn<T,T> neg,T zero,T a)
    expects(g : group(T,add,zero,neg),d : distributive(T,mul,add)) proves(mul(a,zero)==zero && mul(zero,a)==zero)
{
    let s1 : add(zero,zero)==zero = { }
    let s2 : mul(a,add(zero,zero))==add(mul(a,zero),mul(a,zero)) = { }
    let s3 : mul(a,add(zero,zero))==mul(a,zero) = { }
    let s4 : add(mul(a,zero),zero)==mul(a,zero) = { }
    let s5 : add(mul(a,zero),mul(a,zero))==add(mul(a,zero),zero) = { }
    let s6 : mul(a,zero)==zero = { exact group_cancel_left(T,add,zero,neg,mul(a,zero),mul(a,zero),zero); }
    let t2 : mul(add(zero,zero),a)==add(mul(zero,a),mul(zero,a)) = { }
    let t3 : mul(add(zero,zero),a)==mul(zero,a) = { }
    let t4 : add(mul(zero,a),zero)==mul(zero,a) = { }
    let t5 : add(mul(zero,a),mul(zero,a))==add(mul(zero,a),zero) = { }
    let t6 : mul(zero,a)==zero = { exact group_cancel_left(T,add,zero,neg,mul(zero,a),mul(zero,a),zero); }
}
law ring_negate_left(@Type T,@Fn<T,T,T> add,@Fn<T,T,T> mul,@Fn<T,T> neg,T zero,T a,T b)
    expects(g : group(T,add,zero,neg),d : distributive(T,mul,add)) proves(mul(neg(a),b)==neg(mul(a,b)))
{
    let s1 : add(mul(a,b),mul(neg(a),b))==mul(add(a,neg(a)),b) = { }
    let s2 : add(a,neg(a))==zero = { }
    let s3 : mul(b,zero)==zero && mul(zero,b)==zero = { exact ring_zero_absorbing(T,add,mul,neg,zero,b); }
    let s4 : add(mul(a,b),mul(neg(a),b))==zero = { }
    exact group_inverse_unique(T,add,zero,neg,mul(a,b),mul(neg(a),b));
}
law ring_negate_right(@Type T,@Fn<T,T,T> add,@Fn<T,T,T> mul,@Fn<T,T> neg,T zero,T a,T b)
    expects(g : group(T,add,zero,neg),d : distributive(T,mul,add)) proves(mul(a,neg(b))==neg(mul(a,b)))
{
    let s1 : add(mul(a,b),mul(a,neg(b)))==mul(a,add(b,neg(b))) = { }
    let s2 : add(b,neg(b))==zero = { }
    let s3 : mul(a,zero)==zero && mul(zero,a)==zero = { exact ring_zero_absorbing(T,add,mul,neg,zero,a); }
    let s4 : add(mul(a,b),mul(a,neg(b)))==zero = { }
    exact group_inverse_unique(T,add,zero,neg,mul(a,b),mul(a,neg(b)));
}
law ring_negate_both(@Type T,@Fn<T,T,T> add,@Fn<T,T,T> mul,@Fn<T,T> neg,T zero,T a,T b)
    expects(g : group(T,add,zero,neg),d : distributive(T,mul,add)) proves(mul(neg(a),neg(b))==mul(a,b))
{
    let s1 : mul(neg(a),neg(b))==neg(mul(a,neg(b))) = { exact ring_negate_left(T,add,mul,neg,zero,a,neg(b)); }
    let s2 : mul(a,neg(b))==neg(mul(a,b)) = { exact ring_negate_right(T,add,mul,neg,zero,a,b); }
    let s3 : neg(neg(mul(a,b)))==mul(a,b) = { exact group_inverse_involutive(T,add,zero,neg,mul(a,b)); }
}
law ring_is_semiring(@Type T,@Fn<T,T,T> add,@Fn<T,T,T> mul,@Fn<T,T> neg,T zero,T one)
    expects(r : ring(T,add,mul,neg,zero,one)) proves(semiring(T,add,mul,zero,one))
{
    let g : group(T,add,zero,neg) = { }
    let d : distributive(T,mul,add) = { }
    let z : forall(T a){mul(zero,a)==zero && mul(a,zero)==zero} = {
        let w : mul(a,zero)==zero && mul(zero,a)==zero = { exact ring_zero_absorbing(T,add,mul,neg,zero,a); }
    }
}
law lattice_idempotent(@Type T,@Fn<T,T,T> meet,@Fn<T,T,T> join,T a)
    expects(l : lattice(T,meet,join)) proves(meet(a,a)==a && join(a,a)==a)
{
    let s1 : join(a,meet(a,a))==a = { }
    let s2 : meet(a,join(a,meet(a,a)))==a = { }
    let s3 : meet(a,a)==a = { }
    let t1 : meet(a,join(a,a))==a = { }
    let t2 : join(a,meet(a,join(a,a)))==a = { }
    let t3 : join(a,a)==a = { }
}
law lattice_consistent(@Type T,@Fn<T,T,T> meet,@Fn<T,T,T> join,T a,T b)
    expects(l : lattice(T,meet,join)) proves(meet(a,b)==a <==> join(a,b)==b)
{
    let s1 : meet(a,b)==a ==> join(a,b)==b = {
        assume h : meet(a,b)==a;
        let u1 : join(a,b)==join(meet(a,b),b) = { }
        let u2 : join(meet(a,b),b)==join(b,meet(b,a)) = { }
        let u3 : join(b,meet(b,a))==b = { }
    }
    let s2 : join(a,b)==b ==> meet(a,b)==a = {
        assume h : join(a,b)==b;
        let v1 : meet(a,b)==meet(a,join(a,b)) = { }
        let v2 : meet(a,join(a,b))==a = { }
    }
}
law lattice_bounds(@Type T,@Fn<T,T,T> meet,@Fn<T,T,T> join,T bottom,T top,T a)
    expects(l : bounded_lattice(T,meet,join,bottom,top)) proves(meet(a,bottom)==bottom && join(a,top)==top)
{
    let s1 : join(bottom,a)==a = { }
    let s2 : meet(bottom,join(bottom,a))==bottom = { }
    let s3 : meet(bottom,a)==bottom = { }
    let s4 : meet(a,bottom)==bottom = { }
    let t1 : meet(top,a)==a = { }
    let t2 : join(top,meet(top,a))==top = { }
    let t3 : join(top,a)==top = { }
    let t4 : join(a,top)==top = { }
}
law boolean_complement_unique(@Type T,@Fn<T,T,T> meet,@Fn<T,T,T> join,@Fn<T,T> complement,T bottom,T top,T a,T x)
    expects(b : boolean_algebra(T,meet,join,complement,bottom,top),m : meet(a,x)==bottom,j : join(a,x)==top)
    proves(x==complement(a))
{
    let s1 : x==meet(x,top) = { }
    let s2 : join(a,complement(a))==top = { }
    let s3 : meet(x,join(a,complement(a)))==join(meet(x,a),meet(x,complement(a))) = { }
    let s4 : meet(x,a)==bottom = { }
    let s5 : join(bottom,meet(x,complement(a)))==meet(x,complement(a)) = { }
    let s6 : x==meet(x,complement(a)) = { }
    let t1 : complement(a)==meet(complement(a),top) = { }
    let t2 : meet(complement(a),top)==meet(complement(a),join(a,x)) = { }
    let t3 : meet(complement(a),join(a,x))==join(meet(complement(a),a),meet(complement(a),x)) = { }
    let t4 : meet(complement(a),a)==bottom = { }
    let t5 : join(meet(complement(a),a),meet(complement(a),x))==join(bottom,meet(complement(a),x)) = { }
    let t6 : join(bottom,meet(complement(a),x))==meet(complement(a),x) = { }
    let t7 : complement(a)==meet(complement(a),x) = { }
    let t8 : meet(complement(a),x)==meet(x,complement(a)) = { }
}
law boolean_distributive_lattice(@Type T,@Fn<T,T,T> meet,@Fn<T,T,T> join,@Fn<T,T> complement,T bottom,T top)
    expects(b : boolean_algebra(T,meet,join,complement,bottom,top)) proves(distributive_lattice(T,meet,join));
law boolean_complement_involutive(@Type T,@Fn<T,T,T> meet,@Fn<T,T,T> join,@Fn<T,T> complement,T bottom,T top,T a)
    expects(b : boolean_algebra(T,meet,join,complement,bottom,top)) proves(complement(complement(a))==a)
{
    let s1 : meet(complement(a),a)==bottom = { }
    let s2 : join(complement(a),a)==top = { }
    let s3 : a==complement(complement(a)) = {
        exact boolean_complement_unique(T,meet,join,complement,bottom,top,complement(a),a);
    }
}
law partial_order_equal(@Type T,@Fn<T,T,@Prop> r,T a,T b)
    expects(p : partial_order(T,r)) proves(r(a,b) && r(b,a) <==> a==b)
{
    let s1 : r(a,b) && r(b,a) ==> a==b = { }
    let s2 : a==b ==> r(a,b) && r(b,a) = {
        assume h : a==b;
        let u1 : r(a,a) = { }
        let u2 : r(a,b) = { }
        let u3 : r(b,a) = { }
    }
}
law total_order_flip(@Type T,@Fn<T,T,@Prop> r,T a,T b)
    expects(t : total_order(T,r)) proves(!r(a,b) ==> r(b,a))
{
    assume h : !r(a,b);
    let c : r(a,b) || r(b,a) = { }
}
law equivalence_related(@Type T,@Fn<T,T,@Prop> r,T a,T b,T c)
    expects(e : equivalence(T,r),h : r(a,b)) proves(r(a,c) <==> r(b,c));
law lattice_order(@Type T,@Fn<T,T,T> meet,@Fn<T,T,T> join)
    expects(l : lattice(T,meet,join)) proves(partial_order(T,lambda(T a,T b){meet(a,b)==a}))
{
    let refl : forall(T a){meet(a,a)==a} = {
        let i : meet(a,a)==a && join(a,a)==a = { exact lattice_idempotent(T,meet,join,a); }
    }
    let trans : forall(T a,T b,T c){meet(a,b)==a && meet(b,c)==b ==> meet(a,c)==a} = {
        assume h : meet(a,b)==a && meet(b,c)==b;
        let u1 : meet(a,c)==meet(meet(a,b),c) = { }
        let u2 : meet(meet(a,b),c)==meet(a,meet(b,c)) = { }
        let u3 : meet(a,meet(b,c))==meet(a,b) = { }
    }
    let anti : forall(T a,T b){meet(a,b)==a && meet(b,a)==b ==> a==b} = {
        assume h : meet(a,b)==a && meet(b,a)==b;
        let v1 : meet(a,b)==meet(b,a) = { }
    }
}

law integer_additive_group() proves(abelian_group(@Z,lambda(@Z a,@Z b){a+b},@Z(0),lambda(@Z a){@Z(0)-a}));
law integer_multiplicative_monoid() proves(commutative_monoid(@Z,lambda(@Z a,@Z b){a*b},@Z(1)));
law integer_distributive() proves(distributive(@Z,lambda(@Z a,@Z b){a*b},lambda(@Z a,@Z b){a+b}));
law natural_additive_monoid() proves(commutative_monoid(@N,lambda(@N a,@N b){a+b},@N(0)));
law natural_multiplicative_monoid() proves(commutative_monoid(@N,lambda(@N a,@N b){a*b},@N(1)));
law natural_distributive() proves(distributive(@N,lambda(@N a,@N b){a*b},lambda(@N a,@N b){a+b}));
law natural_absorbing() proves(absorbing(@N,lambda(@N a,@N b){a*b},@N(0)));
law integer_total_order() proves(total_order(@Z,lambda(@Z a,@Z b){a<=b}));
law natural_total_order() proves(total_order(@N,lambda(@N a,@N b){a<=b}));
