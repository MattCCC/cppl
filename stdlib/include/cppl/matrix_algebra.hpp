// Matrices of fixed dimensions inherit the algebra of their elements
// (SPEC.md SCHEMA-031, SCHEMA-070, CXXTYPE-016). A matrix is a vector of
// rows, @Sized<@Sized<T,m>,n>; its operations are the pointwise operations
// of <cppl/vector_algebra.hpp> over the row operations. Each structure is
// the vector Law invoked twice, at the elements for the rows and at the
// rows for the matrix; nothing is proven again. All of it erases.
#pragma once
#include <cppl/vector_algebra.hpp>

law matrix_abelian_group(@Type T, @N m, @N n, @Fn<T, T, T> f, T e, @Fn<T, T> g,
                         @Fn<@Sized<T, m>, @Sized<T, m>, @Sized<T, m>> pr, @Fn<@Sized<T, m>, @Sized<T, m>> qr,
                         @Sized<T, m> zr,
                         @Fn<@Sized<@Sized<T, m>, n>, @Sized<@Sized<T, m>, n>, @Sized<@Sized<T, m>, n>> pm,
                         @Fn<@Sized<@Sized<T, m>, n>, @Sized<@Sized<T, m>, n>> qm, @Sized<@Sized<T, m>, n> zm)
    expects (s : abelian_group(T, f, e, g), hr : pointwise(T, m, f, pr), mr : pointwise_unary(T, m, g, qr),
            cr : constant_vector(T, m, e, zr), hm : pointwise(@Sized<T, m>, n, pr, pm),
            mm : pointwise_unary(@Sized<T, m>, n, qr, qm), cm : constant_vector(@Sized<T, m>, n, zr, zm))
    proves (abelian_group(@Sized<@Sized<T, m>, n>, pm, zm, qm))
{
    let r = pointwise_abelian_group(T, m, f, pr, e, g, qr, zr);
    exact pointwise_abelian_group((@Sized<T, m>), n, pr, pm, zr, qr, qm, zm);
}
law matrix_commutative_monoid(@Type T, @N m, @N n, @Fn<T, T, T> f, T e,
                              @Fn<@Sized<T, m>, @Sized<T, m>, @Sized<T, m>> pr, @Sized<T, m> zr,
                              @Fn<@Sized<@Sized<T, m>, n>, @Sized<@Sized<T, m>, n>, @Sized<@Sized<T, m>, n>> pm,
                              @Sized<@Sized<T, m>, n> zm)
    expects (s : commutative_monoid(T, f, e), hr : pointwise(T, m, f, pr), cr : constant_vector(T, m, e, zr),
            hm : pointwise(@Sized<T, m>, n, pr, pm), cm : constant_vector(@Sized<T, m>, n, zr, zm))
    proves (commutative_monoid(@Sized<@Sized<T, m>, n>, pm, zm))
{
    let r = pointwise_commutative_monoid(T, m, f, pr, e, zr);
    exact pointwise_commutative_monoid((@Sized<T, m>), n, pr, pm, zr, zm);
}
law matrix_ring(@Type T, @N m, @N n, @Fn<T, T, T> add, @Fn<T, T, T> mul, @Fn<T, T> neg, T zero, T one,
                @Fn<@Sized<T, m>, @Sized<T, m>, @Sized<T, m>> ra, @Fn<@Sized<T, m>, @Sized<T, m>, @Sized<T, m>> rm,
                @Fn<@Sized<T, m>, @Sized<T, m>> rq, @Sized<T, m> r0, @Sized<T, m> r1,
                @Fn<@Sized<@Sized<T, m>, n>, @Sized<@Sized<T, m>, n>, @Sized<@Sized<T, m>, n>> ma,
                @Fn<@Sized<@Sized<T, m>, n>, @Sized<@Sized<T, m>, n>, @Sized<@Sized<T, m>, n>> mm,
                @Fn<@Sized<@Sized<T, m>, n>, @Sized<@Sized<T, m>, n>> mq, @Sized<@Sized<T, m>, n> m0,
                @Sized<@Sized<T, m>, n> m1)
    expects (r : ring(T, add, mul, neg, zero, one), ha : pointwise(T, m, add, ra), hm : pointwise(T, m, mul, rm),
            hq : pointwise_unary(T, m, neg, rq), c0 : constant_vector(T, m, zero, r0),
            c1 : constant_vector(T, m, one, r1), ga : pointwise(@Sized<T, m>, n, ra, ma),
            gm : pointwise(@Sized<T, m>, n, rm, mm), gq : pointwise_unary(@Sized<T, m>, n, rq, mq),
            d0 : constant_vector(@Sized<T, m>, n, r0, m0), d1 : constant_vector(@Sized<T, m>, n, r1, m1))
    proves (ring(@Sized<@Sized<T, m>, n>, ma, mm, mq, m0, m1))
{
    let rows = pointwise_ring(T, m, add, mul, neg, zero, one, ra, rm, rq, r0, r1);
    exact pointwise_ring((@Sized<T, m>), n, ra, rm, rq, r0, r1, ma, mm, mq, m0, m1);
}
