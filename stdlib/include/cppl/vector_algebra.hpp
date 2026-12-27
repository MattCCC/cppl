// Vectors of a fixed dimension inherit the algebra of their elements
// (SPEC.md SCHEMA-030, SCHEMA-031, SCHEMA-070, SCHEMA-076, CXXTYPE-016). A
// vector is a sized sequence @Sized<T,n>; an operation on vectors is
// specified by its reads, so every operation with those reads is covered.
// Each structure of <cppl/algebra.hpp> holds pointwise and is proven once
// here for every element structure and dimension: a `_at` Law shows one
// index, an `_index` Law its two cases, and vector_extensional the equality.
// A Law that has no identity element to read outside the bound takes any
// element d for it. All of it erases.
#pragma once
#include <cppl/algebra.hpp>

@def pointwise(@Type T, @N n, @Fn<T, T, T> f, @Fn<@Sized<T, n>, @Sized<T, n>, @Sized<T, n>> p)
    : @Prop = forall(@Sized<T, n> v, @Sized<T, n> w, @N i) {
          i < size(p(v, w)) && i < size(v) && i < size(w) ==> p(v, w)[i] == f(v[i], w[i])
      };
@def pointwise_unary(@Type T, @N n, @Fn<T, T> g, @Fn<@Sized<T, n>, @Sized<T, n>> q)
    : @Prop = forall(@Sized<T, n> v, @N i) {
          i < size(q(v)) && i < size(v) ==> q(v)[i] == g(v[i])
      };
@def constant_vector(@Type T, @N n, T e, @Sized<T, n> z) : @Prop = forall(@N i) { i < size(z) ==> z[i] == e };

// SCHEMA-060. The type supplies the common length. No default element
// is needed to compare reads below the two bounds.
law vector_equal_by_reads(@Type T, @N n, @Sized<T, n> s, @Sized<T, n> t)
    expects (h : forall(@N i){i < size(s) && i < size(t) ==> s[i] == t[i]})
    proves (s == t);
law vector_empty_unique(@Type T, @Sized<T, @N(0)> s, @Sized<T, @N(0)> t)
    proves (s == t);
law vector_extensional(@Type T, @N n, @Sized<T, n> s, @Sized<T, n> t, T d)
    expects (h : forall(@N i){branch(i < size(s),u,at(s,i,u),d) == branch(i < size(t),v,at(t,i,v),d)})
    proves (s == t);
law vector_split(@Type T, @N n, @Sized<T, n> v, @N i)
    proves (i < size(v) || !(i < size(v)));
law vector_bound(@Type T, @N n, @Sized<T, n> v, @Sized<T, n> w, @N i)
    expects (x : i < size(v))
    proves (i < size(w));
law vector_outside(@Type T, @N n, @Sized<T, n> v, @Sized<T, n> w, @N i)
    expects (x : !(i < size(v)))
    proves (!(i < size(w)));
law vector_branch_in(@Type T, @N n, @Sized<T, n> s, @Sized<T, n> t, @N k, T d)
    expects (y : k < size(s), z : k < size(t), c : s[k] == t[k])
    proves (branch(k < size(s), g, at(s, k, g), d) == branch(k < size(t), q, at(t, k, q), d));
law vector_branch_out(@Type T, @N n, @Sized<T, n> s, @Sized<T, n> t, @N k, T d)
    expects (y : !(k < size(s)))
    proves (branch(k < size(s), g, at(s, k, g), d) == branch(k < size(t), q, at(t, k, q), d))
{
    let z = vector_outside(T, n, s, t, k);
}
law pointwise_read(@Type T, @N n, @Fn<T, T, T> f, @Fn<@Sized<T, n>, @Sized<T, n>, @Sized<T, n>> p, @Sized<T, n> v,
                   @Sized<T, n> w, @N i)
    expects (h : pointwise(T, n, f, p), x : i < size(p(v, w)), y : i < size(v),
                                                 z : i < size(w))
    proves (p(v, w)[i] == f(v[i], w[i]));
law pointwise_unary_read(@Type T, @N n, @Fn<T, T> g, @Fn<@Sized<T, n>, @Sized<T, n>> q, @Sized<T, n> v, @N i)
    expects (h : pointwise_unary(T, n, g, q), x : i < size(q(v)), y : i < size(v))
    proves (q(v)[i] == g(v[i]));
law constant_read(@Type T, @N n, T e, @Sized<T, n> z, @N i)
    expects (h : constant_vector(T, n, e, z), x : i < size(z))
    proves (z[i] == e);

law associative_apply(@Type T, @Fn<T, T, T> f, T a, T b, T c)
    expects (h : associative(T, f))
    proves (f(f(a, b), c) == f(a, f(b, c)));
law commutative_apply(@Type T, @Fn<T, T, T> f, T a, T b)
    expects (h : commutative(T, f))
    proves (f(a, b) == f(b, a));
law identity_apply(@Type T, @Fn<T, T, T> f, T e, T a)
    expects (h : identity(T, f, e))
    proves (f(e, a) == a && f(a, e) == a);
law inverse_apply(@Type T, @Fn<T, T, T> f, T e, @Fn<T, T> g, T a)
    expects (h : inverse(T, f, e, g))
    proves (f(g(a), a) == e && f(a, g(a)) == e);
law distributive_apply(@Type T, @Fn<T, T, T> mul, @Fn<T, T, T> add, T a, T b, T c)
    expects (h : distributive(T, mul, add))
    proves (mul(a, add(b, c)) == add(mul(a, b), mul(a, c)) && mul(add(a, b), c) == add(mul(a, c), mul(b, c)));
law absorptive_apply(@Type T, @Fn<T, T, T> meet, @Fn<T, T, T> join, T a, T b)
    expects (h : absorptive(T, meet, join))
    proves (meet(a, join(a, b)) == a && join(a, meet(a, b)) == a);

// Associativity.
law pointwise_associative_at(@Type T, @N n, @Fn<T, T, T> f, @Fn<@Sized<T, n>, @Sized<T, n>, @Sized<T, n>> p,
                             @Sized<T, n> u, @Sized<T, n> v, @Sized<T, n> w, @N i)
    expects (a : associative(T, f), h : pointwise(T, n, f, p), l : i < size(p(p(u, v), w)), r : i < size(p(u, p(v, w))))
    proves (p(p(u, v), w)[i] == p(u, p(v, w))[i])
{
    let bu = vector_bound(T, n, p(p(u, v), w), u, i);
    let bv = vector_bound(T, n, p(p(u, v), w), v, i);
    let bw = vector_bound(T, n, p(p(u, v), w), w, i);
    let b1 = vector_bound(T, n, p(p(u, v), w), p(u, v), i);
    let b2 = vector_bound(T, n, p(p(u, v), w), p(v, w), i);
    let h1 = pointwise_read(T, n, f, p, p(u, v), w, i);
    let h2 = pointwise_read(T, n, f, p, u, v, i);
    let h3 = pointwise_read(T, n, f, p, v, w, i);
    let h4 = pointwise_read(T, n, f, p, u, p(v, w), i);
    let a1 = associative_apply(T, f, u[i], v[i], w[i]);
    let e1 : f(p(u,v)[i],w[i]) == f(f(u[i],v[i]),w[i]) = {
    }
    let e2 : f(u[i],p(v,w)[i]) == f(u[i],f(v[i],w[i])) = {
    }
}
law pointwise_associative_index(@Type T, @N n, @Fn<T, T, T> f, @Fn<@Sized<T, n>, @Sized<T, n>, @Sized<T, n>> p,
                                @Sized<T, n> u, @Sized<T, n> v, @Sized<T, n> w, @N k, T d)
    expects (a : associative(T, f), h : pointwise(T, n, f, p))
    proves (branch(k < size(p(p(u, v), w)), g, at(p(p(u, v), w), k, g), d) ==
               branch(k < size(p(u, p(v, w))), q, at(p(u, p(v, w)), k, q), d))
{
    let o : k < size(p(p(u,v),w)) || !(k < size(p(p(u,v),w))) = vector_split(T, n, p(p(u, v), w), k);
    cases o {
        alternative<0> => {
            assume y : k < size(p(p(u,v),w));
            let z = vector_bound(T,n,p(p(u,v),w),p(u,p(v,w)),k);
            let c = pointwise_associative_at(T,n,f,p,u,v,w,k);
            exact vector_branch_in(T,n,p(p(u,v),w),p(u,p(v,w)),k,d);
        }

        alternative<1> => {
            assume y : !(k < size(p(p(u,v),w)));
            exact vector_branch_out(T,n,p(p(u,v),w),p(u,p(v,w)),k,d);
        }
    }
}
law pointwise_associative(@Type T, @N n, @Fn<T, T, T> f, @Fn<@Sized<T, n>, @Sized<T, n>, @Sized<T, n>> p, T d)
    expects (a : associative(T, f), h : pointwise(T, n, f, p))
    proves (associative(@Sized<T, n>, p))
{
    let x : forall(@Sized<T,n> u,@Sized<T,n> v,@Sized<T,n> w){p(p(u,v),w) == p(u,p(v,w))} = {
        let e : forall(@N k){branch(k < size(p(p(u,v),w)),g,at(p(p(u,v),w),k,g),d) ==
                             branch(k < size(p(u,p(v,w))),q,at(p(u,p(v,w)),k,q),d)} = {
            let c = pointwise_associative_index(T,n,f,p,u,v,w,k,d);
        }
        exact vector_extensional(T,n,p(p(u,v),w),p(u,p(v,w)),d);
    }
}

// Commutativity.
law pointwise_commutative_at(@Type T, @N n, @Fn<T, T, T> f, @Fn<@Sized<T, n>, @Sized<T, n>, @Sized<T, n>> p,
                             @Sized<T, n> u, @Sized<T, n> v, @N i)
    expects (c : commutative(T, f), h : pointwise(T, n, f, p), l : i < size(p(u, v)), r : i < size(p(v, u)))
    proves (p(u, v)[i] == p(v, u)[i])
{
    let bu = vector_bound(T, n, p(u, v), u, i);
    let bv = vector_bound(T, n, p(u, v), v, i);
    let h1 = pointwise_read(T, n, f, p, u, v, i);
    let h2 = pointwise_read(T, n, f, p, v, u, i);
    let c1 = commutative_apply(T, f, u[i], v[i]);
}
law pointwise_commutative_index(@Type T, @N n, @Fn<T, T, T> f, @Fn<@Sized<T, n>, @Sized<T, n>, @Sized<T, n>> p,
                                @Sized<T, n> u, @Sized<T, n> v, @N k, T d)
    expects (c : commutative(T, f), h : pointwise(T, n, f, p))
    proves (branch(k < size(p(u, v)), g, at(p(u, v), k, g), d) == branch(k < size(p(v, u)), q, at(p(v, u), k, q), d))
{
    let o : k < size(p(u,v)) || !(k < size(p(u,v))) = vector_split(T, n, p(u, v), k);
    cases o {
        alternative<0> => {
            assume y : k < size(p(u,v));
            let z = vector_bound(T,n,p(u,v),p(v,u),k);
            let e = pointwise_commutative_at(T,n,f,p,u,v,k);
            exact vector_branch_in(T,n,p(u,v),p(v,u),k,d);
        }

        alternative<1> => {
            assume y : !(k < size(p(u,v)));
            exact vector_branch_out(T,n,p(u,v),p(v,u),k,d);
        }
    }
}
law pointwise_commutative(@Type T, @N n, @Fn<T, T, T> f, @Fn<@Sized<T, n>, @Sized<T, n>, @Sized<T, n>> p, T d)
    expects (c : commutative(T, f), h : pointwise(T, n, f, p))
    proves (commutative(@Sized<T, n>, p))
{
    let x : forall(@Sized<T,n> u,@Sized<T,n> v){p(u,v) == p(v,u)} = {
        let e : forall(@N k){branch(k < size(p(u,v)),g,at(p(u,v),k,g),d) == branch(k < size(p(v,u)),q,at(p(v,u),k,q),d)} = {
            let c1 = pointwise_commutative_index(T,n,f,p,u,v,k,d);
        }
        exact vector_extensional(T,n,p(u,v),p(v,u),d);
    }
}

// Identity: the constant vector of the identity element.
law pointwise_identity_left_at(@Type T, @N n, @Fn<T, T, T> f, @Fn<@Sized<T, n>, @Sized<T, n>, @Sized<T, n>> p, T e,
                               @Sized<T, n> z, @Sized<T, n> v, @N i)
    expects (u : identity(T, f, e), h : pointwise(T, n, f, p), c : constant_vector(T, n, e, z), l : i < size(p(z, v)),
            r : i < size(v))
    proves (p(z, v)[i] == v[i])
{
    let bz = vector_bound(T, n, v, z, i);
    let h1 = pointwise_read(T, n, f, p, z, v, i);
    let c1 = constant_read(T, n, e, z, i);
    let u1 = identity_apply(T, f, e, v[i]);
    let e1 : f(z[i],v[i]) == f(e,v[i]) = {
    }
}
law pointwise_identity_right_at(@Type T, @N n, @Fn<T, T, T> f, @Fn<@Sized<T, n>, @Sized<T, n>, @Sized<T, n>> p, T e,
                                @Sized<T, n> z, @Sized<T, n> v, @N i)
    expects (u : identity(T, f, e), h : pointwise(T, n, f, p), c : constant_vector(T, n, e, z), l : i < size(p(v, z)),
            r : i < size(v))
    proves (p(v, z)[i] == v[i])
{
    let bz = vector_bound(T, n, v, z, i);
    let h1 = pointwise_read(T, n, f, p, v, z, i);
    let c1 = constant_read(T, n, e, z, i);
    let u1 = identity_apply(T, f, e, v[i]);
    let e1 : f(v[i],z[i]) == f(v[i],e) = {
    }
}
law pointwise_identity_index(@Type T, @N n, @Fn<T, T, T> f, @Fn<@Sized<T, n>, @Sized<T, n>, @Sized<T, n>> p, T e,
                             @Sized<T, n> z, @Sized<T, n> v, @N k)
    expects (u : identity(T, f, e), h : pointwise(T, n, f, p), c : constant_vector(T, n, e, z))
    proves (branch(k < size(p(z, v)), g, at(p(z, v), k, g), e) == branch(k < size(v), q, at(v, k, q), e) &&
               branch(k < size(p(v, z)), g, at(p(v, z), k, g), e) == branch(k < size(v), q, at(v, k, q), e))
{
    let o : k < size(v) || !(k < size(v)) = vector_split(T, n, v, k);
    cases o {
        alternative<0> => {
            assume y : k < size(v);
            let zl = vector_bound(T,n,v,p(z,v),k);
            let zr = vector_bound(T,n,v,p(v,z),k);
            let el = pointwise_identity_left_at(T,n,f,p,e,z,v,k);
            let er = pointwise_identity_right_at(T,n,f,p,e,z,v,k);
            let bl = vector_branch_in(T,n,p(z,v),v,k,e);
            let br = vector_branch_in(T,n,p(v,z),v,k,e);
        }

        alternative<1> => {
            assume y : !(k < size(v));
            let zl = vector_outside(T,n,v,p(z,v),k);
            let zr = vector_outside(T,n,v,p(v,z),k);
            let bl = vector_branch_out(T,n,p(z,v),v,k,e);
            let br = vector_branch_out(T,n,p(v,z),v,k,e);
        }
    }
}
law pointwise_identity(@Type T, @N n, @Fn<T, T, T> f, @Fn<@Sized<T, n>, @Sized<T, n>, @Sized<T, n>> p, T e,
                       @Sized<T, n> z)
    expects (u : identity(T, f, e), h : pointwise(T, n, f, p),
                                               c : constant_vector(T, n, e, z))
    proves (identity(@Sized<T, n>, p, z))
{
    let x : forall(@Sized<T,n> v){p(z,v) == v && p(v,z) == v} = {
        let b : forall(@N k){branch(k < size(p(z,v)),g,at(p(z,v),k,g),e) == branch(k < size(v),q,at(v,k,q),e) &&
                             branch(k < size(p(v,z)),g,at(p(v,z),k,g),e) == branch(k < size(v),q,at(v,k,q),e)} = {
            let i1 = pointwise_identity_index(T,n,f,p,e,z,v,k);
        }
        let l : forall(@N k){branch(k < size(p(z,v)),g,at(p(z,v),k,g),e) == branch(k < size(v),q,at(v,k,q),e)} = {
        }
        let r : forall(@N k){branch(k < size(p(v,z)),g,at(p(v,z),k,g),e) == branch(k < size(v),q,at(v,k,q),e)} = {
        }
        let xl : p(z,v) == v = {
            exact vector_extensional(T,n,p(z,v),v,e);
        }
        let xr : p(v,z) == v = {
            exact vector_extensional(T,n,p(v,z),v,e);
        }
    }
}

// Inverse: the pointwise inverse of each element. A vector equals the
// constant vector of e when each of its entries is e.
law vector_constant_equal(@Type T, @N n, T e, @Sized<T, n> s, @Sized<T, n> z)
    expects (c : constant_vector(T,n,e,z),w : forall(@N i){i < size(s) ==> s[i] == e})
    proves (s == z)
{
    let b : forall(@N k){branch(k < size(s),g,at(s,k,g),e) == branch(k < size(z),q,at(z,k,q),e)} = {
        let o : k < size(s) || !(k < size(s)) = vector_split(T,n,s,k);
        cases o {
            alternative<0> => {
                assume y : k < size(s);
                let x = vector_bound(T,n,s,z,k);
                let a : s[k] == e = {
                }
                let d = constant_read(T,n,e,z,k);
                exact vector_branch_in(T,n,s,z,k,e);
            }

            alternative<1> => {
                assume y : !(k < size(s));
                exact vector_branch_out(T,n,s,z,k,e);
            }
        }
    }
    exact vector_extensional(T, n, s, z, e);
}
law pointwise_inverse_left_at(@Type T, @N n, @Fn<T, T, T> f, @Fn<@Sized<T, n>, @Sized<T, n>, @Sized<T, n>> p, T e,
                              @Fn<T, T> g, @Fn<@Sized<T, n>, @Sized<T, n>> q, @Sized<T, n> v, @N i)
    expects (u : inverse(T, f, e, g), h : pointwise(T, n, f, p), m : pointwise_unary(T, n, g, q),
            l : i < size(p(q(v), v)))
    proves (p(q(v), v)[i] == e)
{
    let bv = vector_bound(T, n, p(q(v), v), v, i);
    let bq = vector_bound(T, n, p(q(v), v), q(v), i);
    let h1 = pointwise_read(T, n, f, p, q(v), v, i);
    let m1 = pointwise_unary_read(T, n, g, q, v, i);
    let u1 = inverse_apply(T, f, e, g, v[i]);
    let e1 : f(q(v)[i],v[i]) == f(g(v[i]),v[i]) = {
    }
}
law pointwise_inverse_right_at(@Type T, @N n, @Fn<T, T, T> f, @Fn<@Sized<T, n>, @Sized<T, n>, @Sized<T, n>> p, T e,
                               @Fn<T, T> g, @Fn<@Sized<T, n>, @Sized<T, n>> q, @Sized<T, n> v, @N i)
    expects (u : inverse(T, f, e, g), h : pointwise(T, n, f, p), m : pointwise_unary(T, n, g, q),
            l : i < size(p(v, q(v))))
    proves (p(v, q(v))[i] == e)
{
    let bv = vector_bound(T, n, p(v, q(v)), v, i);
    let bq = vector_bound(T, n, p(v, q(v)), q(v), i);
    let h1 = pointwise_read(T, n, f, p, v, q(v), i);
    let m1 = pointwise_unary_read(T, n, g, q, v, i);
    let u1 = inverse_apply(T, f, e, g, v[i]);
    let e1 : f(v[i],q(v)[i]) == f(v[i],g(v[i])) = {
    }
}
law pointwise_inverse(@Type T, @N n, @Fn<T, T, T> f, @Fn<@Sized<T, n>, @Sized<T, n>, @Sized<T, n>> p, T e, @Fn<T, T> g,
                      @Fn<@Sized<T, n>, @Sized<T, n>> q, @Sized<T, n> z)
    expects (u : inverse(T, f, e, g), h : pointwise(T, n, f, p), m : pointwise_unary(T, n, g, q),
            c : constant_vector(T, n, e, z))
    proves (inverse(@Sized<T, n>, p, z, q))
{
    let x : forall(@Sized<T,n> v){p(q(v),v) == z && p(v,q(v)) == z} = {
        let l : forall(@N i){i < size(p(q(v),v)) ==> p(q(v),v)[i] == e} = {
            assume y : i < size(p(q(v),v));
            exact pointwise_inverse_left_at(T,n,f,p,e,g,q,v,i);
        }
        let r : forall(@N i){i < size(p(v,q(v))) ==> p(v,q(v))[i] == e} = {
            assume y : i < size(p(v,q(v)));
            exact pointwise_inverse_right_at(T,n,f,p,e,g,q,v,i);
        }
        let xl : p(q(v),v) == z = {
            exact vector_constant_equal(T,n,e,p(q(v),v),z);
        }
        let xr : p(v,q(v)) == z = {
            exact vector_constant_equal(T,n,e,p(v,q(v)),z);
        }
    }
}

// Distributivity of one pointwise operation over another.
law pointwise_distributive_left_at(@Type T, @N n, @Fn<T, T, T> mul, @Fn<T, T, T> add,
                                   @Fn<@Sized<T, n>, @Sized<T, n>, @Sized<T, n>> pm,
                                   @Fn<@Sized<T, n>, @Sized<T, n>, @Sized<T, n>> pa, @Sized<T, n> u, @Sized<T, n> v,
                                   @Sized<T, n> w, @N i)
    expects (d : distributive(T, mul, add), hm : pointwise(T, n, mul, pm), ha : pointwise(T, n, add, pa),
            l : i < size(pm(u, pa(v, w))), r : i < size(pa(pm(u, v), pm(u, w))))
    proves (pm(u, pa(v, w))[i] == pa(pm(u, v), pm(u, w))[i])
{
    let bu = vector_bound(T, n, pm(u, pa(v, w)), u, i);
    let bv = vector_bound(T, n, pm(u, pa(v, w)), v, i);
    let bw = vector_bound(T, n, pm(u, pa(v, w)), w, i);
    let b1 = vector_bound(T, n, pm(u, pa(v, w)), pa(v, w), i);
    let b2 = vector_bound(T, n, pm(u, pa(v, w)), pm(u, v), i);
    let b3 = vector_bound(T, n, pm(u, pa(v, w)), pm(u, w), i);
    let h1 = pointwise_read(T, n, mul, pm, u, pa(v, w), i);
    let h2 = pointwise_read(T, n, add, pa, v, w, i);
    let h3 = pointwise_read(T, n, add, pa, pm(u, v), pm(u, w), i);
    let h4 = pointwise_read(T, n, mul, pm, u, v, i);
    let h5 = pointwise_read(T, n, mul, pm, u, w, i);
    let d1 = distributive_apply(T, mul, add, u[i], v[i], w[i]);
    let e1 : mul(u[i],pa(v,w)[i]) == mul(u[i],add(v[i],w[i])) = {
    }
    let e2 : add(pm(u,v)[i],pm(u,w)[i]) == add(mul(u[i],v[i]),mul(u[i],w[i])) = {
    }
}
law pointwise_distributive_right_at(@Type T, @N n, @Fn<T, T, T> mul, @Fn<T, T, T> add,
                                    @Fn<@Sized<T, n>, @Sized<T, n>, @Sized<T, n>> pm,
                                    @Fn<@Sized<T, n>, @Sized<T, n>, @Sized<T, n>> pa, @Sized<T, n> u, @Sized<T, n> v,
                                    @Sized<T, n> w, @N i)
    expects (d : distributive(T, mul, add), hm : pointwise(T, n, mul, pm), ha : pointwise(T, n, add, pa),
            l : i < size(pm(pa(u, v), w)), r : i < size(pa(pm(u, w), pm(v, w))))
    proves (pm(pa(u, v), w)[i] == pa(pm(u, w), pm(v, w))[i])
{
    let bu = vector_bound(T, n, pm(pa(u, v), w), u, i);
    let bv = vector_bound(T, n, pm(pa(u, v), w), v, i);
    let bw = vector_bound(T, n, pm(pa(u, v), w), w, i);
    let b1 = vector_bound(T, n, pm(pa(u, v), w), pa(u, v), i);
    let b2 = vector_bound(T, n, pm(pa(u, v), w), pm(u, w), i);
    let b3 = vector_bound(T, n, pm(pa(u, v), w), pm(v, w), i);
    let h1 = pointwise_read(T, n, mul, pm, pa(u, v), w, i);
    let h2 = pointwise_read(T, n, add, pa, u, v, i);
    let h3 = pointwise_read(T, n, add, pa, pm(u, w), pm(v, w), i);
    let h4 = pointwise_read(T, n, mul, pm, u, w, i);
    let h5 = pointwise_read(T, n, mul, pm, v, w, i);
    let d1 = distributive_apply(T, mul, add, u[i], v[i], w[i]);
    let e1 : mul(pa(u,v)[i],w[i]) == mul(add(u[i],v[i]),w[i]) = {
    }
    let e2 : add(pm(u,w)[i],pm(v,w)[i]) == add(mul(u[i],w[i]),mul(v[i],w[i])) = {
    }
}
law pointwise_distributive_left_index(@Type T, @N n, @Fn<T, T, T> mul, @Fn<T, T, T> add,
                                      @Fn<@Sized<T, n>, @Sized<T, n>, @Sized<T, n>> pm,
                                      @Fn<@Sized<T, n>, @Sized<T, n>, @Sized<T, n>> pa, @Sized<T, n> u, @Sized<T, n> v,
                                      @Sized<T, n> w, @N k, T d)
    expects (x : distributive(T, mul, add), hm : pointwise(T, n, mul, pm), ha : pointwise(T, n, add, pa))
    proves (branch(k < size(pm(u, pa(v, w))), g, at(pm(u, pa(v, w)), k, g), d) ==
               branch(k < size(pa(pm(u, v), pm(u, w))), q, at(pa(pm(u, v), pm(u, w)), k, q), d))
{
    let o : k < size(pm(u,pa(v,w))) || !(k < size(pm(u,pa(v,w)))) = vector_split(T, n, pm(u, pa(v, w)), k);
    cases o {
        alternative<0> => {
            assume y : k < size(pm(u,pa(v,w)));
            let z = vector_bound(T,n,pm(u,pa(v,w)),pa(pm(u,v),pm(u,w)),k);
            let c = pointwise_distributive_left_at(T,n,mul,add,pm,pa,u,v,w,k);
            exact vector_branch_in(T,n,pm(u,pa(v,w)),pa(pm(u,v),pm(u,w)),k,d);
        }

        alternative<1> => {
            assume y : !(k < size(pm(u,pa(v,w))));
            exact vector_branch_out(T,n,pm(u,pa(v,w)),pa(pm(u,v),pm(u,w)),k,d);
        }
    }
}
law pointwise_distributive_right_index(@Type T, @N n, @Fn<T, T, T> mul, @Fn<T, T, T> add,
                                       @Fn<@Sized<T, n>, @Sized<T, n>, @Sized<T, n>> pm,
                                       @Fn<@Sized<T, n>, @Sized<T, n>, @Sized<T, n>> pa, @Sized<T, n> u, @Sized<T, n> v,
                                       @Sized<T, n> w, @N k, T d)
    expects (x : distributive(T, mul, add), hm : pointwise(T, n, mul, pm), ha : pointwise(T, n, add, pa))
    proves (branch(k < size(pm(pa(u, v), w)), g, at(pm(pa(u, v), w), k, g), d) ==
               branch(k < size(pa(pm(u, w), pm(v, w))), q, at(pa(pm(u, w), pm(v, w)), k, q), d))
{
    let o : k < size(pm(pa(u,v),w)) || !(k < size(pm(pa(u,v),w))) = vector_split(T, n, pm(pa(u, v), w), k);
    cases o {
        alternative<0> => {
            assume y : k < size(pm(pa(u,v),w));
            let z = vector_bound(T,n,pm(pa(u,v),w),pa(pm(u,w),pm(v,w)),k);
            let c = pointwise_distributive_right_at(T,n,mul,add,pm,pa,u,v,w,k);
            exact vector_branch_in(T,n,pm(pa(u,v),w),pa(pm(u,w),pm(v,w)),k,d);
        }

        alternative<1> => {
            assume y : !(k < size(pm(pa(u,v),w)));
            exact vector_branch_out(T,n,pm(pa(u,v),w),pa(pm(u,w),pm(v,w)),k,d);
        }
    }
}
law pointwise_distributive(@Type T, @N n, @Fn<T, T, T> mul, @Fn<T, T, T> add,
                           @Fn<@Sized<T, n>, @Sized<T, n>, @Sized<T, n>> pm,
                           @Fn<@Sized<T, n>, @Sized<T, n>, @Sized<T, n>> pa, T d)
    expects (x : distributive(T, mul, add), hm : pointwise(T, n, mul, pm), ha : pointwise(T, n, add, pa))
    proves (distributive(@Sized<T, n>, pm, pa))
{
    let s : forall(@Sized<T,n> u,@Sized<T,n> v,@Sized<T,n> w){pm(u,pa(v,w)) == pa(pm(u,v),pm(u,w)) &&
                                                             pm(pa(u,v),w) == pa(pm(u,w),pm(v,w))} = {
        let l : forall(@N k){branch(k < size(pm(u,pa(v,w))),g,at(pm(u,pa(v,w)),k,g),d) ==
                             branch(k < size(pa(pm(u,v),pm(u,w))),q,at(pa(pm(u,v),pm(u,w)),k,q),d)} = {
            let c = pointwise_distributive_left_index(T,n,mul,add,pm,pa,u,v,w,k,d);
        }
        let r : forall(@N k){branch(k < size(pm(pa(u,v),w)),g,at(pm(pa(u,v),w),k,g),d) ==
                             branch(k < size(pa(pm(u,w),pm(v,w))),q,at(pa(pm(u,w),pm(v,w)),k,q),d)} = {
            let c = pointwise_distributive_right_index(T,n,mul,add,pm,pa,u,v,w,k,d);
        }
        let xl : pm(u,pa(v,w)) == pa(pm(u,v),pm(u,w)) = {
            exact vector_extensional(T,n,pm(u,pa(v,w)),pa(pm(u,v),pm(u,w)),d);
        }
        let xr : pm(pa(u,v),w) == pa(pm(u,w),pm(v,w)) = {
            exact vector_extensional(T,n,pm(pa(u,v),w),pa(pm(u,w),pm(v,w)),d);
        }
    }
}

// Absorption of two pointwise operations.
law pointwise_absorptive_at(@Type T, @N n, @Fn<T, T, T> meet, @Fn<T, T, T> join,
                            @Fn<@Sized<T, n>, @Sized<T, n>, @Sized<T, n>> pm,
                            @Fn<@Sized<T, n>, @Sized<T, n>, @Sized<T, n>> pj, @Sized<T, n> u, @Sized<T, n> v, @N i)
    expects (a : absorptive(T, meet, join), hm : pointwise(T, n, meet, pm), hj : pointwise(T, n, join, pj),
            l : i < size(u), r : i < size(pm(u, pj(u, v))), s : i < size(pj(u, pm(u, v))))
    proves (pm(u, pj(u, v))[i] == u[i] && pj(u, pm(u, v))[i] == u[i])
{
    let bv = vector_bound(T, n, u, v, i);
    let b1 = vector_bound(T, n, u, pj(u, v), i);
    let b2 = vector_bound(T, n, u, pm(u, v), i);
    let h1 = pointwise_read(T, n, meet, pm, u, pj(u, v), i);
    let h2 = pointwise_read(T, n, join, pj, u, v, i);
    let h3 = pointwise_read(T, n, join, pj, u, pm(u, v), i);
    let h4 = pointwise_read(T, n, meet, pm, u, v, i);
    let a1 = absorptive_apply(T, meet, join, u[i], v[i]);
    let e1 : meet(u[i],pj(u,v)[i]) == meet(u[i],join(u[i],v[i])) = {
    }
    let e2 : join(u[i],pm(u,v)[i]) == join(u[i],meet(u[i],v[i])) = {
    }
}
law pointwise_absorptive_meet_index(@Type T, @N n, @Fn<T, T, T> meet, @Fn<T, T, T> join,
                                    @Fn<@Sized<T, n>, @Sized<T, n>, @Sized<T, n>> pm,
                                    @Fn<@Sized<T, n>, @Sized<T, n>, @Sized<T, n>> pj, @Sized<T, n> u, @Sized<T, n> v,
                                    @N k, T d)
    expects (a : absorptive(T, meet, join), hm : pointwise(T, n, meet, pm), hj : pointwise(T, n, join, pj))
    proves (branch(k < size(pm(u, pj(u, v))), g, at(pm(u, pj(u, v)), k, g), d) ==
               branch(k < size(u), q, at(u, k, q), d))
{
    let o : k < size(u) || !(k < size(u)) = vector_split(T, n, u, k);
    cases o {
        alternative<0> => {
            assume y : k < size(u);
            let zm = vector_bound(T,n,u,pm(u,pj(u,v)),k);
            let zj = vector_bound(T,n,u,pj(u,pm(u,v)),k);
            let c = pointwise_absorptive_at(T,n,meet,join,pm,pj,u,v,k);
            exact vector_branch_in(T,n,pm(u,pj(u,v)),u,k,d);
        }

        alternative<1> => {
            assume y : !(k < size(u));
            let zm = vector_outside(T,n,u,pm(u,pj(u,v)),k);
            exact vector_branch_out(T,n,pm(u,pj(u,v)),u,k,d);
        }
    }
}
law pointwise_absorptive_join_index(@Type T, @N n, @Fn<T, T, T> meet, @Fn<T, T, T> join,
                                    @Fn<@Sized<T, n>, @Sized<T, n>, @Sized<T, n>> pm,
                                    @Fn<@Sized<T, n>, @Sized<T, n>, @Sized<T, n>> pj, @Sized<T, n> u, @Sized<T, n> v,
                                    @N k, T d)
    expects (a : absorptive(T, meet, join), hm : pointwise(T, n, meet, pm), hj : pointwise(T, n, join, pj))
    proves (branch(k < size(pj(u, pm(u, v))), g, at(pj(u, pm(u, v)), k, g), d) ==
               branch(k < size(u), q, at(u, k, q), d))
{
    let o : k < size(u) || !(k < size(u)) = vector_split(T, n, u, k);
    cases o {
        alternative<0> => {
            assume y : k < size(u);
            let zm = vector_bound(T,n,u,pm(u,pj(u,v)),k);
            let zj = vector_bound(T,n,u,pj(u,pm(u,v)),k);
            let c = pointwise_absorptive_at(T,n,meet,join,pm,pj,u,v,k);
            exact vector_branch_in(T,n,pj(u,pm(u,v)),u,k,d);
        }

        alternative<1> => {
            assume y : !(k < size(u));
            let zj = vector_outside(T,n,u,pj(u,pm(u,v)),k);
            exact vector_branch_out(T,n,pj(u,pm(u,v)),u,k,d);
        }
    }
}
law pointwise_absorptive(@Type T, @N n, @Fn<T, T, T> meet, @Fn<T, T, T> join,
                         @Fn<@Sized<T, n>, @Sized<T, n>, @Sized<T, n>> pm,
                         @Fn<@Sized<T, n>, @Sized<T, n>, @Sized<T, n>> pj, T d)
    expects (a : absorptive(T, meet, join), hm : pointwise(T, n, meet, pm), hj : pointwise(T, n, join, pj))
    proves (absorptive(@Sized<T, n>, pm, pj))
{
    let s : forall(@Sized<T,n> u,@Sized<T,n> v){pm(u,pj(u,v)) == u && pj(u,pm(u,v)) == u} = {
        let l : forall(@N k){branch(k < size(pm(u,pj(u,v))),g,at(pm(u,pj(u,v)),k,g),d) == branch(k < size(u),q,at(u,k,q),d)} = {
            let c = pointwise_absorptive_meet_index(T,n,meet,join,pm,pj,u,v,k,d);
        }
        let r : forall(@N k){branch(k < size(pj(u,pm(u,v))),g,at(pj(u,pm(u,v)),k,g),d) == branch(k < size(u),q,at(u,k,q),d)} = {
            let c = pointwise_absorptive_join_index(T,n,meet,join,pm,pj,u,v,k,d);
        }
        let xl : pm(u,pj(u,v)) == u = {
            exact vector_extensional(T,n,pm(u,pj(u,v)),u,d);
        }
        let xr : pj(u,pm(u,v)) == u = {
            exact vector_extensional(T,n,pj(u,pm(u,v)),u,d);
        }
    }
}

// The structures of <cppl/algebra.hpp>, pointwise.
law pointwise_semigroup(@Type T, @N n, @Fn<T, T, T> f, @Fn<@Sized<T, n>, @Sized<T, n>, @Sized<T, n>> p, T d)
    expects (s : semigroup(T, f), h : pointwise(T, n, f, p))
    proves (semigroup(@Sized<T, n>, p))
{
    exact pointwise_associative(T, n, f, p, d);
}
law pointwise_monoid(@Type T, @N n, @Fn<T, T, T> f, @Fn<@Sized<T, n>, @Sized<T, n>, @Sized<T, n>> p, T e,
                     @Sized<T, n> z)
    expects (s : monoid(T, f, e), h : pointwise(T, n, f, p),
                                             c : constant_vector(T, n, e, z))
    proves (monoid(@Sized<T, n>, p, z))
{
    let a = pointwise_associative(T, n, f, p, e);
    let i = pointwise_identity(T, n, f, p, e, z);
}
law pointwise_commutative_monoid(@Type T, @N n, @Fn<T, T, T> f, @Fn<@Sized<T, n>, @Sized<T, n>, @Sized<T, n>> p, T e,
                                 @Sized<T, n> z)
    expects (s : commutative_monoid(T, f, e), h : pointwise(T, n, f, p), c : constant_vector(T, n, e, z))
    proves (commutative_monoid(@Sized<T, n>, p, z))
{
    let m = pointwise_monoid(T, n, f, p, e, z);
    let k = pointwise_commutative(T, n, f, p, e);
}
law pointwise_group(@Type T, @N n, @Fn<T, T, T> f, @Fn<@Sized<T, n>, @Sized<T, n>, @Sized<T, n>> p, T e, @Fn<T, T> g,
                    @Fn<@Sized<T, n>, @Sized<T, n>> q, @Sized<T, n> z)
    expects (s : group(T, f, e, g), h : pointwise(T, n, f, p), m : pointwise_unary(T, n, g, q),
            c : constant_vector(T, n, e, z))
    proves (group(@Sized<T, n>, p, z, q))
{
    let o = pointwise_monoid(T, n, f, p, e, z);
    let i = pointwise_inverse(T, n, f, p, e, g, q, z);
}
law pointwise_abelian_group(@Type T, @N n, @Fn<T, T, T> f, @Fn<@Sized<T, n>, @Sized<T, n>, @Sized<T, n>> p, T e,
                            @Fn<T, T> g, @Fn<@Sized<T, n>, @Sized<T, n>> q, @Sized<T, n> z)
    expects (s : abelian_group(T, f, e, g), h : pointwise(T, n, f, p), m : pointwise_unary(T, n, g, q),
            c : constant_vector(T, n, e, z))
    proves (abelian_group(@Sized<T, n>, p, z, q))
{
    let o = pointwise_group(T, n, f, p, e, g, q, z);
    let k = pointwise_commutative(T, n, f, p, e);
}
law pointwise_ring(@Type T, @N n, @Fn<T, T, T> add, @Fn<T, T, T> mul, @Fn<T, T> neg, T zero, T one,
                   @Fn<@Sized<T, n>, @Sized<T, n>, @Sized<T, n>> pa, @Fn<@Sized<T, n>, @Sized<T, n>, @Sized<T, n>> pm,
                   @Fn<@Sized<T, n>, @Sized<T, n>> q, @Sized<T, n> z0, @Sized<T, n> z1)
    expects (r : ring(T, add, mul, neg, zero, one), ha : pointwise(T, n, add, pa), hm : pointwise(T, n, mul, pm),
            hq : pointwise_unary(T, n, neg, q), c0 : constant_vector(T, n, zero, z0),
            c1 : constant_vector(T, n, one, z1))
    proves (ring(@Sized<T, n>, pa, pm, q, z0, z1))
{
    let a = pointwise_abelian_group(T, n, add, pa, zero, neg, q, z0);
    let m = pointwise_monoid(T, n, mul, pm, one, z1);
    let d = pointwise_distributive(T, n, mul, add, pm, pa, zero);
}
law pointwise_lattice(@Type T, @N n, @Fn<T, T, T> meet, @Fn<T, T, T> join,
                      @Fn<@Sized<T, n>, @Sized<T, n>, @Sized<T, n>> pm,
                      @Fn<@Sized<T, n>, @Sized<T, n>, @Sized<T, n>> pj, T d)
    expects (l : lattice(T, meet, join), hm : pointwise(T, n, meet, pm), hj : pointwise(T, n, join, pj))
    proves (lattice(@Sized<T, n>, pm, pj))
{
    let ma = pointwise_associative(T, n, meet, pm, d);
    let mc = pointwise_commutative(T, n, meet, pm, d);
    let ja = pointwise_associative(T, n, join, pj, d);
    let jc = pointwise_commutative(T, n, join, pj, d);
    let ab = pointwise_absorptive(T, n, meet, join, pm, pj, d);
}
law pointwise_distributive_lattice(@Type T, @N n, @Fn<T, T, T> meet, @Fn<T, T, T> join,
                                   @Fn<@Sized<T, n>, @Sized<T, n>, @Sized<T, n>> pm,
                                   @Fn<@Sized<T, n>, @Sized<T, n>, @Sized<T, n>> pj, T d)
    expects (l : distributive_lattice(T, meet, join), hm : pointwise(T, n, meet, pm), hj : pointwise(T, n, join, pj))
    proves (distributive_lattice(@Sized<T, n>, pm, pj))
{
    let a = pointwise_lattice(T, n, meet, join, pm, pj, d);
    let b = pointwise_distributive(T, n, meet, join, pm, pj, d);
}
