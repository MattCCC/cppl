// Multisets as finite maps from elements to their counts (SPEC.md SCHEMA-028,
// SCHEMA-030, SCHEMA-031, SCHEMA-070). An absent element counts zero, so two
// maps with the same counts are the same multiset: the multiset laws hold up
// to `same_counts`, an equivalence. The sub-multiset order is a preorder of
// <cppl/algebra.hpp>, antisymmetric up to the same counts, and a sum is
// specified by its counts, so every operation with those counts is covered.
// All of it erases.
#pragma once
#include <cppl/algebra.hpp>

@def count(@Map<@Z, @N> m, @Z x) : @N = branch(contains(m, x), h, at(m, x, h), @N(0));
@def submultiset(@Map<@Z, @N> a, @Map<@Z, @N> b) : @Prop = forall(@Z x) { count(a, x) <= count(b, x) };
@def same_counts(@Map<@Z, @N> a, @Map<@Z, @N> b) : @Prop = forall(@Z x) { count(a, x) == count(b, x) };
@def empty_multiset(@Map<@Z, @N> e) : @Prop = forall(@Z x) {
    count(e, x) == @N(0)
};
@def multiset_sum(@Fn<@Map<@Z, @N>, @Map<@Z, @N>, @Map<@Z, @N>> s)
    : @Prop = forall(@Map<@Z, @N> a, @Map<@Z, @N> b, @Z x) {
          count(s(a, b), x) == count(a, x) + count(b, x)
      };

law count_order_transitive(@Map<@Z, @N> a, @Map<@Z, @N> b, @Map<@Z, @N> c, @Z x)
    expects (p : count(a, x) <= count(b, x), q : count(b, x) <= count(c, x))
    proves (count(a, x) <= count(c, x));
law count_order_antisymmetric(@Map<@Z, @N> a, @Map<@Z, @N> b, @Z x)
    expects (p : count(a, x) <= count(b, x), q : count(b, x) <= count(a, x))
    proves (count(a, x) == count(b, x));
law submultiset_reflexive(@Map<@Z, @N> a)
    proves (submultiset(a, a));
law submultiset_transitive(@Map<@Z, @N> a, @Map<@Z, @N> b, @Map<@Z, @N> c)
    expects (p : submultiset(a, b), q : submultiset(b, c))
    proves (submultiset(a, c))
{
    let s : forall(@Z x){count(a, x) <= count(c, x)} = {
        let p1 = p(x);
        let q1 = q(x);
        exact count_order_transitive(a, b, c, x);
    }
}
law submultiset_preorder()
    proves (preorder(@Map<@Z, @N>, lambda(@Map<@Z, @N> a, @Map<@Z, @N> b){submultiset(a, b)}))
{
    let r : forall(@Map<@Z, @N> a){submultiset(a, a)} = {
        let m = submultiset_reflexive(a);
    }
    let t : forall(@Map<@Z, @N> a, @Map<@Z, @N> b, @Map<@Z, @N> c){submultiset(a, b) && submultiset(b, c) ==> submultiset(a, c)} = {
        assume g : submultiset(a, b) && submultiset(b, c);
        let ab : submultiset(a, b) = {
        }
        let bc : submultiset(b, c) = {
        }
        exact submultiset_transitive(a, b, c);
    }
}
law submultiset_antisymmetric(@Map<@Z, @N> a, @Map<@Z, @N> b)
    expects (p : submultiset(a, b), q : submultiset(b, a))
    proves (same_counts(a, b))
{
    let s : forall(@Z x){count(a, x) == count(b, x)} = {
        let p1 = p(x);
        let q1 = q(x);
        exact count_order_antisymmetric(a, b, x);
    }
}
law count_equal_symmetric(@Map<@Z, @N> a, @Map<@Z, @N> b, @Z x)
    expects (p : count(a, x) == count(b, x))
    proves (count(b, x) == count(a, x));
law count_equal_transitive(@Map<@Z, @N> a, @Map<@Z, @N> b, @Map<@Z, @N> c, @Z x)
    expects (p : count(a, x) == count(b, x), q : count(b, x) == count(c, x))
    proves (count(a, x) == count(c, x));
law same_counts_equivalence()
    proves (equivalence(@Map<@Z, @N>, lambda(@Map<@Z, @N> a, @Map<@Z, @N> b){same_counts(a, b)}))
{
    let r : forall(@Map<@Z, @N> a){same_counts(a, a)} = {
    }
    let y : forall(@Map<@Z, @N> a, @Map<@Z, @N> b){same_counts(a, b) ==> same_counts(b, a)} = {
        assume g : same_counts(a, b);
        let s : forall(@Z x){count(b, x) == count(a, x)} = {
            let g1 = g(x);
            exact count_equal_symmetric(a, b, x);
        }
    }
    let t : forall(@Map<@Z, @N> a, @Map<@Z, @N> b, @Map<@Z, @N> c){same_counts(a, b) && same_counts(b, c) ==> same_counts(a, c)} = {
        assume g : same_counts(a, b) && same_counts(b, c);
        let ab : same_counts(a, b) = {
        }
        let bc : same_counts(b, c) = {
        }
        let s : forall(@Z x){count(a, x) == count(c, x)} = {
            let p1 = ab(x);
            let q1 = bc(x);
            exact count_equal_transitive(a, b, c, x);
        }
    }
}
law count_order_of_equal(@Map<@Z, @N> a, @Map<@Z, @N> b, @Z x)
    expects (p : count(a, x) == count(b, x))
    proves (count(a, x) <= count(b, x) && count(b, x) <= count(a, x));
law same_counts_submultiset(@Map<@Z, @N> a, @Map<@Z, @N> b)
    expects (p : same_counts(a, b))
    proves (submultiset(a, b) && submultiset(b, a))
{
    let l : forall(@Z x){count(a, x) <= count(b, x)} = {
        let p1 = p(x);
        let c = count_order_of_equal(a, b, x);
    }
    let r : forall(@Z x){count(b, x) <= count(a, x)} = {
        let p1 = p(x);
        let c = count_order_of_equal(a, b, x);
    }
}

// Counts of a sum, one element at a time.
law count_sum_commutative(@Map<@Z, @N> a, @Map<@Z, @N> b, @Map<@Z, @N> ab, @Map<@Z, @N> ba, @Z x)
    expects (p : count(ab, x) == count(a, x) + count(b, x), q : count(ba, x) == count(b, x) + count(a, x))
    proves (count(ab, x) == count(ba, x));
law count_sum_associative(@Map<@Z, @N> a, @Map<@Z, @N> b, @Map<@Z, @N> c, @Map<@Z, @N> ab, @Map<@Z, @N> bc,
                          @Map<@Z, @N> l, @Map<@Z, @N> r, @Z x)
    expects (p : count(ab, x) == count(a, x) + count(b, x), q : count(l, x) == count(ab, x) + count(c, x),
            u : count(bc, x) == count(b, x) + count(c, x), v : count(r, x) == count(a, x) + count(bc, x))
    proves (count(l, x) == count(r, x));
law count_sum_zero(@Map<@Z, @N> a, @Map<@Z, @N> e, @Map<@Z, @N> ea, @Map<@Z, @N> ae, @Z x)
    expects (z : count(e, x) == @N(0), p : count(ea, x) == count(e, x) + count(a, x),
            q : count(ae, x) == count(a, x) + count(e, x))
    proves (count(ea, x) == count(a, x) && count(ae, x) == count(a, x));
law count_sum_monotone(@Map<@Z, @N> a, @Map<@Z, @N> b, @Map<@Z, @N> c, @Map<@Z, @N> ac, @Map<@Z, @N> bc, @Z x)
    expects (o : count(a, x) <= count(b, x), p : count(ac, x) == count(a, x) + count(c, x),
            q : count(bc, x) == count(b, x) + count(c, x))
    proves (count(ac, x) <= count(bc, x));
law count_sum_cancel(@Map<@Z, @N> a, @Map<@Z, @N> b, @Map<@Z, @N> c, @Map<@Z, @N> ac, @Map<@Z, @N> bc, @Z x)
    expects (o : count(ac, x) <= count(bc, x), p : count(ac, x) == count(a, x) + count(c, x),
            q : count(bc, x) == count(b, x) + count(c, x))
    proves (count(a, x) <= count(b, x));
law count_sum_upper(@Map<@Z, @N> a, @Map<@Z, @N> b, @Map<@Z, @N> ab, @Z x)
    expects (p : count(ab, x) == count(a, x) + count(b, x))
    proves (count(a, x) <= count(ab, x) && count(b, x) <= count(ab, x));

// A sum specified by its counts.
law multiset_sum_count(@Fn<@Map<@Z, @N>, @Map<@Z, @N>, @Map<@Z, @N>> s, @Map<@Z, @N> a, @Map<@Z, @N> b, @Z x)
    expects (h : multiset_sum(s))
    proves (count(s(a, b), x) == count(a, x) + count(b, x));
law multiset_sum_commutative(@Fn<@Map<@Z, @N>, @Map<@Z, @N>, @Map<@Z, @N>> s, @Map<@Z, @N> a, @Map<@Z, @N> b)
    expects (h : multiset_sum(s))
    proves (same_counts(s(a, b), s(b, a)))
{
    let e : forall(@Z x){count(s(a, b), x) == count(s(b, a), x)} = {
        let l = multiset_sum_count(s, a, b, x);
        let r = multiset_sum_count(s, b, a, x);
        exact count_sum_commutative(a, b, s(a, b), s(b, a), x);
    }
}
law multiset_sum_associative(@Fn<@Map<@Z, @N>, @Map<@Z, @N>, @Map<@Z, @N>> s, @Map<@Z, @N> a, @Map<@Z, @N> b,
                             @Map<@Z, @N> c)
    expects (h : multiset_sum(s))
    proves (same_counts(s(s(a, b), c), s(a, s(b, c))))
{
    let e : forall(@Z x){count(s(s(a, b), c), x) == count(s(a, s(b, c)), x)} = {
        let l1 = multiset_sum_count(s, a, b, x);
        let l2 = multiset_sum_count(s, s(a, b), c, x);
        let r1 = multiset_sum_count(s, b, c, x);
        let r2 = multiset_sum_count(s, a, s(b, c), x);
        exact count_sum_associative(a, b, c, s(a, b), s(b, c), s(s(a, b), c), s(a, s(b, c)), x);
    }
}
law multiset_sum_identity(@Fn<@Map<@Z, @N>, @Map<@Z, @N>, @Map<@Z, @N>> s, @Map<@Z, @N> e, @Map<@Z, @N> a)
    expects (h : multiset_sum(s), z : empty_multiset(e))
    proves (same_counts(s(e, a), a) && same_counts(s(a, e), a))
{
    let both : forall(@Z x){count(s(e, a), x) == count(a, x) && count(s(a, e), x) == count(a, x)} = {
        let z1 = z(x);
        let l = multiset_sum_count(s, e, a, x);
        let r = multiset_sum_count(s, a, e, x);
        exact count_sum_zero(a, e, s(e, a), s(a, e), x);
    }
    let l : forall(@Z x){count(s(e, a), x) == count(a, x)} = {
        let b1 = both(x);
    }
    let r : forall(@Z x){count(s(a, e), x) == count(a, x)} = {
        let b1 = both(x);
    }
}
law multiset_sum_monotone(@Fn<@Map<@Z, @N>, @Map<@Z, @N>, @Map<@Z, @N>> s, @Map<@Z, @N> a, @Map<@Z, @N> b,
                          @Map<@Z, @N> c)
    expects (h : multiset_sum(s), p : submultiset(a, b))
    proves (submultiset(s(a, c), s(b, c)))
{
    let l : forall(@Z x){count(s(a, c), x) <= count(s(b, c), x)} = {
        let p1 = p(x);
        let c1 = multiset_sum_count(s, a, c, x);
        let c2 = multiset_sum_count(s, b, c, x);
        exact count_sum_monotone(a, b, c, s(a, c), s(b, c), x);
    }
}
law multiset_sum_cancel(@Fn<@Map<@Z, @N>, @Map<@Z, @N>, @Map<@Z, @N>> s, @Map<@Z, @N> a, @Map<@Z, @N> b, @Map<@Z, @N> c)
    expects (h : multiset_sum(s), p : submultiset(s(a, c), s(b, c)))
    proves (submultiset(a, b))
{
    let l : forall(@Z x){count(a, x) <= count(b, x)} = {
        let p1 = p(x);
        let c1 = multiset_sum_count(s, a, c, x);
        let c2 = multiset_sum_count(s, b, c, x);
        exact count_sum_cancel(a, b, c, s(a, c), s(b, c), x);
    }
}
law multiset_sum_upper(@Fn<@Map<@Z, @N>, @Map<@Z, @N>, @Map<@Z, @N>> s, @Map<@Z, @N> a, @Map<@Z, @N> b)
    expects (h : multiset_sum(s))
    proves (submultiset(a, s(a, b)) && submultiset(b, s(a, b)))
{
    let both : forall(@Z x){count(a, x) <= count(s(a, b), x) && count(b, x) <= count(s(a, b), x)} = {
        let c = multiset_sum_count(s, a, b, x);
        exact count_sum_upper(a, b, s(a, b), x);
    }
    let l : forall(@Z x){count(a, x) <= count(s(a, b), x)} = {
        let b1 = both(x);
    }
    let r : forall(@Z x){count(b, x) <= count(s(a, b), x)} = {
        let b1 = both(x);
    }
}
