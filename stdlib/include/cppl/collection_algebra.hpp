// Collection Laws over the canonical observations size, at and contains
// (SPEC.md CXXTYPE-006, CXXTYPE-015, CXXTYPE-016, SCHEMA-030, SCHEMA-070).
// Union, intersection and difference of finite sets are specified by their
// membership, so every operation with that membership is covered; the
// lattice, monoid and order Laws are the abstract ones of <cppl/algebra.hpp>
// at the subset order, invoked rather than proven again. Sequences are
// equal by length and elements. All of it erases.
#pragma once
#include <cppl/algebra.hpp>

@def subset(@Set<@Z> a, @Set<@Z> b) : @Prop = forall(@Z k) { contains(a, k) ==> contains(b, k) };
@def disjoint(@Set<@Z> a, @Set<@Z> b) : @Prop = forall(@Z k) { !(contains(a, k) && contains(b, k)) };
@def empty_set(@Set<@Z> e) : @Prop = forall(@Z k) { !contains(e, k) };
@def union_operation(@Fn<@Set<@Z>, @Set<@Z>, @Set<@Z>> u)
    : @Prop = forall(@Set<@Z> a, @Set<@Z> b, @Z k) {
          contains(u(a, b), k) <==> contains(a, k) || contains(b, k)
      };
@def intersection_operation(@Fn<@Set<@Z>, @Set<@Z>, @Set<@Z>> i)
    : @Prop = forall(@Set<@Z> a, @Set<@Z> b, @Z k) {
          contains(i(a, b), k) <==> contains(a, k) && contains(b, k)
      };
@def difference_operation(@Fn<@Set<@Z>, @Set<@Z>, @Set<@Z>> d)
    : @Prop = forall(@Set<@Z> a, @Set<@Z> b, @Z k) {
          contains(d(a, b), k) <==> contains(a, k) && !contains(b, k)
      };

law set_extensional(@Set<@Z> a, @Set<@Z> b)
    expects (h : forall(@Z k){contains(a,k) <==> contains(b,k)})
    proves (a == b);
law set_subset_member(@Set<@Z> a, @Set<@Z> b, @Z k)
    expects (h : subset(a, b), x : contains(a, k))
    proves (contains(b, k));
law set_union_member(@Fn<@Set<@Z>, @Set<@Z>, @Set<@Z>> u, @Set<@Z> a, @Set<@Z> b, @Z k)
    expects (h : union_operation(u))
    proves (contains(u(a, b), k) <==> contains(a, k) || contains(b, k));
law set_intersection_member(@Fn<@Set<@Z>, @Set<@Z>, @Set<@Z>> i, @Set<@Z> a, @Set<@Z> b, @Z k)
    expects (h : intersection_operation(i))
    proves (contains(i(a, b), k) <==> contains(a, k) && contains(b, k));
law set_difference_member(@Fn<@Set<@Z>, @Set<@Z>, @Set<@Z>> d, @Set<@Z> a, @Set<@Z> b, @Z k)
    expects (h : difference_operation(d))
    proves (contains(d(a, b), k) <==> contains(a, k) && !contains(b, k));

law set_subset_antisymmetric(@Set<@Z> a, @Set<@Z> b)
    expects (x : subset(a, b), y : subset(b, a))
    proves (a == b)
{
    let m : forall(@Z k){(contains(a,k) <==> contains(b,k))} = {
        let f : contains(a,k) ==> contains(b,k) = {
            assume p : contains(a,k);
            exact set_subset_member(a,b,k);
        }
        let g : contains(b,k) ==> contains(a,k) = {
            assume q : contains(b,k);
            exact set_subset_member(b,a,k);
        }
    }
    exact set_extensional(a, b);
}
law set_subset_partial_order()
    proves (partial_order(@Set<@Z>, lambda(@Set<@Z> a, @Set<@Z> b){subset(a, b)}))
{
    let r : forall(@Set<@Z> a){subset(a,a)} = {
    }
    let t : forall(@Set<@Z> a,@Set<@Z> b,@Set<@Z> c){subset(a,b) && subset(b,c) ==> subset(a,c)} = {
    }
    let s : forall(@Set<@Z> a,@Set<@Z> b){subset(a,b) && subset(b,a) ==> a==b} = {
        assume g : subset(a,b) && subset(b,a);
        let ab : subset(a,b) = {
        }
        let ba : subset(b,a) = {
        }
        exact set_subset_antisymmetric(a,b);
    }
}
law set_union_join(@Fn<@Set<@Z>, @Set<@Z>, @Set<@Z>> u)
    expects (h : union_operation(u))
    proves (join_of(@Set<@Z>, lambda(@Set<@Z> a, @Set<@Z> b){subset(a, b)}, u))
{
    let up : forall(@Set<@Z> a,@Set<@Z> b){subset(a,u(a,b)) && subset(b,u(a,b))} = {
        let l : forall(@Z k){contains(a,k) ==> contains(u(a,b),k)} = {
            let m = set_union_member(u,a,b,k);
        }
        let r : forall(@Z k){contains(b,k) ==> contains(u(a,b),k)} = {
            let m = set_union_member(u,a,b,k);
        }
    }
    let lub : forall(@Set<@Z> a,@Set<@Z> b,@Set<@Z> c){subset(a,c) && subset(b,c) ==> subset(u(a,b),c)} = {
        assume g : subset(a,c) && subset(b,c);
        let ac : subset(a,c) = {
        }
        let bc : subset(b,c) = {
        }
        let w : forall(@Z k){contains(u(a,b),k) ==> contains(c,k)} = {
            assume x : contains(u(a,b),k);
            let o : contains(a,k) || contains(b,k) = {
                let m = set_union_member(u,a,b,k);
            }
            let p : contains(a,k) ==> contains(c,k) = {
                assume y : contains(a,k);
                exact set_subset_member(a,c,k);
            }
            let q : contains(b,k) ==> contains(c,k) = {
                assume y : contains(b,k);
                exact set_subset_member(b,c,k);
            }
        }
    }
}
law set_intersection_meet(@Fn<@Set<@Z>, @Set<@Z>, @Set<@Z>> i)
    expects (h : intersection_operation(i))
    proves (meet_of(@Set<@Z>, lambda(@Set<@Z> a, @Set<@Z> b){subset(a, b)}, i))
{
    let low : forall(@Set<@Z> a,@Set<@Z> b){subset(i(a,b),a) && subset(i(a,b),b)} = {
        let l : forall(@Z k){contains(i(a,b),k) ==> contains(a,k)} = {
            let m = set_intersection_member(i,a,b,k);
        }
        let r : forall(@Z k){contains(i(a,b),k) ==> contains(b,k)} = {
            let m = set_intersection_member(i,a,b,k);
        }
    }
    let glb : forall(@Set<@Z> a,@Set<@Z> b,@Set<@Z> c){subset(c,a) && subset(c,b) ==> subset(c,i(a,b))} = {
        assume g : subset(c,a) && subset(c,b);
        let ca : subset(c,a) = {
        }
        let cb : subset(c,b) = {
        }
        let w : forall(@Z k){contains(c,k) ==> contains(i(a,b),k)} = {
            assume x : contains(c,k);
            let p : contains(a,k) = {
                exact set_subset_member(c,a,k);
            }
            let q : contains(b,k) = {
                exact set_subset_member(c,b,k);
            }
            let m = set_intersection_member(i,a,b,k);
        }
    }
}
law set_empty_least(@Set<@Z> e)
    expects (z : empty_set(e))
    proves (least(@Set<@Z>, lambda(@Set<@Z> a, @Set<@Z> b){subset(a, b)}, e));
law set_lattice(@Fn<@Set<@Z>, @Set<@Z>, @Set<@Z>> i, @Fn<@Set<@Z>, @Set<@Z>, @Set<@Z>> u)
    expects (hi : intersection_operation(i), hu : union_operation(u))
    proves (lattice(@Set<@Z>, i, u))
{
    let p = set_subset_partial_order();
    let j = set_union_join(u);
    let m = set_intersection_meet(i);
    exact order_lattice(@Set<@Z>, lambda(@Set<@Z> x, @Set<@Z> y){subset(x, y)}, i, u);
}
law set_union_monoid(@Fn<@Set<@Z>, @Set<@Z>, @Set<@Z>> u, @Set<@Z> e)
    expects (hu : union_operation(u), z : empty_set(e))
    proves (commutative_monoid(@Set<@Z>, u, e))
{
    let p = set_subset_partial_order();
    let j = set_union_join(u);
    let l = set_empty_least(e);
    exact order_join_monoid(@Set<@Z>, lambda(@Set<@Z> x, @Set<@Z> y){subset(x, y)}, u, e);
}
law set_subset_union(@Fn<@Set<@Z>, @Set<@Z>, @Set<@Z>> u, @Set<@Z> a, @Set<@Z> b)
    expects (hu : union_operation(u))
    proves (subset(a, b) <==> u(a, b) == b)
{
    let p = set_subset_partial_order();
    let j = set_union_join(u);
    exact join_order(@Set<@Z>, lambda(@Set<@Z> x, @Set<@Z> y){subset(x, y)}, u, a, b);
}
law set_intersection_distributes(@Fn<@Set<@Z>, @Set<@Z>, @Set<@Z>> i, @Fn<@Set<@Z>, @Set<@Z>, @Set<@Z>> u, @Set<@Z> a,
                                 @Set<@Z> b, @Set<@Z> c)
    expects (hi : intersection_operation(i), hu : union_operation(u))
    proves (i(a, u(b, c)) == u(i(a, b), i(a, c)))
{
    let m : forall(@Z k){(contains(i(a,u(b,c)),k) <==> contains(u(i(a,b),i(a,c)),k))} = {
        let f : contains(i(a,u(b,c)),k) ==> contains(u(i(a,b),i(a,c)),k) = {
            assume x : contains(i(a,u(b,c)),k);
            let sa : contains(a,k) = {
                let m1 = set_intersection_member(i,a,u(b,c),k);
            }
            let sb : contains(b,k) || contains(c,k) = {
                let m1 = set_intersection_member(i,a,u(b,c),k);
                let s0 : contains(u(b,c),k) = {
                }
                let m2 = set_union_member(u,b,c,k);
            }
            let pb : contains(b,k) ==> contains(i(a,b),k) = {
                assume q : contains(b,k);
                let m3 = set_intersection_member(i,a,b,k);
            }
            let pc : contains(c,k) ==> contains(i(a,c),k) = {
                assume q : contains(c,k);
                let m4 = set_intersection_member(i,a,c,k);
            }
            let o : contains(i(a,b),k) || contains(i(a,c),k) = {
            }
            let m5 = set_union_member(u,i(a,b),i(a,c),k);
        }
        let g : contains(u(i(a,b),i(a,c)),k) ==> contains(i(a,u(b,c)),k) = {
            assume y : contains(u(i(a,b),i(a,c)),k);
            let o : contains(i(a,b),k) || contains(i(a,c),k) = {
                let m5 = set_union_member(u,i(a,b),i(a,c),k);
            }
            let pb : contains(i(a,b),k) ==> contains(a,k) && contains(b,k) = {
                let m3 = set_intersection_member(i,a,b,k);
            }
            let pc : contains(i(a,c),k) ==> contains(a,k) && contains(c,k) = {
                let m4 = set_intersection_member(i,a,c,k);
            }
            let s : contains(a,k) && (contains(b,k) || contains(c,k)) = {
            }
            let t : contains(u(b,c),k) = {
                let m2 = set_union_member(u,b,c,k);
            }
            let m1 = set_intersection_member(i,a,u(b,c),k);
        }
    }
    exact set_extensional(i(a, u(b, c)), u(i(a, b), i(a, c)));
}
law set_intersection_distributes_right(@Fn<@Set<@Z>, @Set<@Z>, @Set<@Z>> i, @Fn<@Set<@Z>, @Set<@Z>, @Set<@Z>> u,
                                       @Set<@Z> a, @Set<@Z> b, @Set<@Z> c)
    expects (hi : intersection_operation(i), hu : union_operation(u))
    proves (i(u(a, b), c) == u(i(a, c), i(b, c)))
{
    let m : forall(@Z k){(contains(i(u(a,b),c),k) <==> contains(u(i(a,c),i(b,c)),k))} = {
        let f : contains(i(u(a,b),c),k) ==> contains(u(i(a,c),i(b,c)),k) = {
            assume x : contains(i(u(a,b),c),k);
            let sc : contains(c,k) = {
                let m1 = set_intersection_member(i,u(a,b),c,k);
            }
            let sa : contains(a,k) || contains(b,k) = {
                let m1 = set_intersection_member(i,u(a,b),c,k);
                let s0 : contains(u(a,b),k) = {
                }
                let m2 = set_union_member(u,a,b,k);
            }
            let pa : contains(a,k) ==> contains(i(a,c),k) = {
                assume q : contains(a,k);
                let m3 = set_intersection_member(i,a,c,k);
            }
            let pb : contains(b,k) ==> contains(i(b,c),k) = {
                assume q : contains(b,k);
                let m4 = set_intersection_member(i,b,c,k);
            }
            let o : contains(i(a,c),k) || contains(i(b,c),k) = {
            }
            let m5 = set_union_member(u,i(a,c),i(b,c),k);
        }
        let g : contains(u(i(a,c),i(b,c)),k) ==> contains(i(u(a,b),c),k) = {
            assume y : contains(u(i(a,c),i(b,c)),k);
            let o : contains(i(a,c),k) || contains(i(b,c),k) = {
                let m5 = set_union_member(u,i(a,c),i(b,c),k);
            }
            let pa : contains(i(a,c),k) ==> contains(a,k) && contains(c,k) = {
                let m3 = set_intersection_member(i,a,c,k);
            }
            let pb : contains(i(b,c),k) ==> contains(b,k) && contains(c,k) = {
                let m4 = set_intersection_member(i,b,c,k);
            }
            let s : (contains(a,k) || contains(b,k)) && contains(c,k) = {
            }
            let t : contains(u(a,b),k) = {
                let m2 = set_union_member(u,a,b,k);
            }
            let m1 = set_intersection_member(i,u(a,b),c,k);
        }
    }
    exact set_extensional(i(u(a, b), c), u(i(a, c), i(b, c)));
}
law set_distributive_lattice(@Fn<@Set<@Z>, @Set<@Z>, @Set<@Z>> i, @Fn<@Set<@Z>, @Set<@Z>, @Set<@Z>> u)
    expects (hi : intersection_operation(i), hu : union_operation(u))
    proves (distributive_lattice(@Set<@Z>, i, u))
{
    let l = set_lattice(i, u);
    let d : forall(@Set<@Z> a,@Set<@Z> b,@Set<@Z> c){i(a,u(b,c))==u(i(a,b),i(a,c)) && i(u(a,b),c)==u(i(a,c),i(b,c))} = {
        let x = set_intersection_distributes(i,u,a,b,c);
        let y = set_intersection_distributes_right(i,u,a,b,c);
    }
}
law set_difference_subset(@Fn<@Set<@Z>, @Set<@Z>, @Set<@Z>> d, @Set<@Z> a, @Set<@Z> b)
    expects (hd : difference_operation(d))
    proves (subset(d(a, b), a) && disjoint(d(a, b), b))
{
    let s : forall(@Z k){contains(d(a,b),k) ==> contains(a,k)} = {
        let m = set_difference_member(d,a,b,k);
    }
    let t : forall(@Z k){!(contains(d(a,b),k) && contains(b,k))} = {
        let m = set_difference_member(d,a,b,k);
    }
}
law set_difference_self(@Fn<@Set<@Z>, @Set<@Z>, @Set<@Z>> d, @Set<@Z> a)
    expects (hd : difference_operation(d))
    proves (empty_set(d(a, a)))
{
    let s : forall(@Z k){!contains(d(a,a),k)} = {
        let m = set_difference_member(d,a,a,k);
    }
}
law set_difference_union(@Fn<@Set<@Z>, @Set<@Z>, @Set<@Z>> d, @Fn<@Set<@Z>, @Set<@Z>, @Set<@Z>> u, @Set<@Z> a,
                         @Set<@Z> b, @Set<@Z> c)
    expects (hd : difference_operation(d), hu : union_operation(u))
    proves (d(a, u(b, c)) == d(d(a, b), c))
{
    let m : forall(@Z k){(contains(d(a,u(b,c)),k) <==> contains(d(d(a,b),c),k))} = {
        let f : contains(d(a,u(b,c)),k) ==> contains(d(d(a,b),c),k) = {
            assume x : contains(d(a,u(b,c)),k);
            let s : contains(a,k) && !contains(u(b,c),k) = {
                let m1 = set_difference_member(d,a,u(b,c),k);
            }
            let t : !contains(b,k) && !contains(c,k) = {
                let m2 = set_union_member(u,b,c,k);
            }
            let v : contains(d(a,b),k) = {
                let m3 = set_difference_member(d,a,b,k);
            }
            let m4 = set_difference_member(d,d(a,b),c,k);
        }
        let g : contains(d(d(a,b),c),k) ==> contains(d(a,u(b,c)),k) = {
            assume y : contains(d(d(a,b),c),k);
            let s : contains(d(a,b),k) && !contains(c,k) = {
                let m4 = set_difference_member(d,d(a,b),c,k);
            }
            let t : contains(a,k) && !contains(b,k) = {
                let m3 = set_difference_member(d,a,b,k);
            }
            let v : !contains(u(b,c),k) = {
                let m2 = set_union_member(u,b,c,k);
            }
            let m1 = set_difference_member(d,a,u(b,c),k);
        }
    }
    exact set_extensional(d(a, u(b, c)), d(d(a, b), c));
}

// SCHEMA-060. The bounds justify both reads even when T has no value.
law seq_equal_by_reads(@Type T, @Seq<T> s, @Seq<T> t)
    expects (n : size(s) == size(t), h : forall(@N i){i < size(s) && i < size(t) ==> s[i] == t[i]})
    proves (s == t);
law seq_empty_unique(@Type T, @Seq<T> s, @Seq<T> t)
    expects (a : size(s) == @N(0), b : size(t) == @N(0))
    proves (s == t);
law seq_extensional(@Type T, @Seq<T> s, @Seq<T> t, T d)
    expects (n : size(s)==size(t),h : forall(@N i){branch(i < size(s),u,at(s,i,u),d) == branch(i < size(t),v,at(t,i,v),d)})
    proves (s == t);
law seq_length_equivalence(@Type T)
    proves (equivalence(@Seq<T>, lambda(@Seq<T> s, @Seq<T> t){size(s) == size(t)}))
{
    let r : forall(@Seq<T> s){size(s) == size(s)} = {
    }
    let y : forall(@Seq<T> s,@Seq<T> t){size(s) == size(t) ==> size(t) == size(s)} = {
    }
    let o : forall(@Seq<T> s,@Seq<T> t,@Seq<T> w){size(s) == size(t) && size(t) == size(w) ==> size(s) == size(w)} = {
    }
}
