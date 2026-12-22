// Laws of the finite set constructions set_union, set_intersection,
// set_difference, insert, erase and filter (SPEC.md SCHEMA-031, SCHEMA-085,
// CXXTYPE-016). A construction is observed only through membership and
// extensional equality, so each Law is a statement about membership or an
// equation of sets, proven once for every element type. All of it erases.
#pragma once

law set_union_contains(@Type T, @Set<T> a, @Set<T> b, T x)
    proves (contains(set_union(a, b), x) <==> contains(a, x) || contains(b, x));
law set_intersection_contains(@Type T, @Set<T> a, @Set<T> b, T x)
    proves (contains(set_intersection(a, b), x) <==> contains(a, x) && contains(b, x));
law set_difference_contains(@Type T, @Set<T> a, @Set<T> b, T x)
    proves (contains(set_difference(a, b), x) <==> contains(a, x) && !contains(b, x));
law set_insert_contains(@Type T, @Set<T> a, T x, T y)
    proves (contains(insert(a, x), y) <==> y == x || contains(a, y));
law set_erase_contains(@Type T, @Set<T> a, T x, T y)
    proves (contains(erase(a, x), y) <==> !(y == x) && contains(a, y));
law set_filter_contains(@Type T, @Set<T> a, @Fn<T, bool> p, T x)
    proves (contains(filter(a, p), x) <==> contains(a, x) && holds(p(x)));
law set_difference_self_excludes(@Type T, @Set<T> a, T x)
    proves (!contains(set_difference(a, a), x));

law set_union_commutative(@Type T, @Set<T> a, @Set<T> b)
    proves (set_union(a, b) == set_union(b, a));
law set_union_associative(@Type T, @Set<T> a, @Set<T> b, @Set<T> c)
    proves (set_union(set_union(a, b), c) == set_union(a, set_union(b, c)));
law set_union_idempotent(@Type T, @Set<T> a)
    proves (set_union(a, a) == a);
law set_intersection_commutative(@Type T, @Set<T> a, @Set<T> b)
    proves (set_intersection(a, b) == set_intersection(b, a));
law set_intersection_associative(@Type T, @Set<T> a, @Set<T> b, @Set<T> c)
    proves (set_intersection(set_intersection(a, b), c) == set_intersection(a, set_intersection(b, c)));
law set_intersection_idempotent(@Type T, @Set<T> a)
    proves (set_intersection(a, a) == a);
law set_union_absorbs(@Type T, @Set<T> a, @Set<T> b)
    proves (set_union(a, set_intersection(a, b)) == a);
law set_intersection_absorbs(@Type T, @Set<T> a, @Set<T> b)
    proves (set_intersection(a, set_union(a, b)) == a);
law set_intersection_distributes_union(@Type T, @Set<T> a, @Set<T> b, @Set<T> c)
    proves (set_intersection(a, set_union(b, c)) == set_union(set_intersection(a, b), set_intersection(a, c)));
law set_union_distributes_intersection(@Type T, @Set<T> a, @Set<T> b, @Set<T> c)
    proves (set_union(a, set_intersection(b, c)) == set_intersection(set_union(a, b), set_union(a, c)));

law set_difference_of_union(@Type T, @Set<T> u, @Set<T> a, @Set<T> b)
    proves (set_difference(u, set_union(a, b)) == set_intersection(set_difference(u, a), set_difference(u, b)));
law set_difference_twice(@Type T, @Set<T> a, @Set<T> b, @Set<T> c)
    proves (set_difference(set_difference(a, b), c) == set_difference(a, set_union(b, c)));
law set_intersection_difference(@Type T, @Set<T> a, @Set<T> b)
    proves (set_intersection(a, set_difference(a, b)) == set_difference(a, b));

law set_insert_commutative(@Type T, @Set<T> a, T x, T y)
    proves (insert(insert(a, x), y) == insert(insert(a, y), x));
law set_insert_idempotent(@Type T, @Set<T> a, T x)
    proves (insert(insert(a, x), x) == insert(a, x));
law set_insert_union(@Type T, @Set<T> a, @Set<T> b, T x)
    proves (set_union(insert(a, x), b) == insert(set_union(a, b), x));
law set_erase_commutative(@Type T, @Set<T> a, T x, T y)
    proves (erase(erase(a, x), y) == erase(erase(a, y), x));
law set_erase_idempotent(@Type T, @Set<T> a, T x)
    proves (erase(erase(a, x), x) == erase(a, x));
law set_erase_insert(@Type T, @Set<T> a, T x)
    proves (erase(insert(a, x), x) == erase(a, x));
law set_erase_difference(@Type T, @Set<T> a, @Set<T> b, T x)
    proves (erase(set_difference(a, b), x) == set_difference(erase(a, x), b));

law set_filter_union(@Type T, @Set<T> a, @Set<T> b, @Fn<T, bool> p)
    proves (filter(set_union(a, b), p) == set_union(filter(a, p), filter(b, p)));
law set_filter_intersection(@Type T, @Set<T> a, @Set<T> b, @Fn<T, bool> p)
    proves (filter(set_intersection(a, b), p) == set_intersection(filter(a, p), filter(b, p)));
law set_filter_difference(@Type T, @Set<T> a, @Set<T> b, @Fn<T, bool> p)
    proves (filter(set_difference(a, b), p) == set_difference(filter(a, p), b));
law set_filter_idempotent(@Type T, @Set<T> a, @Fn<T, bool> p)
    proves (filter(filter(a, p), p) == filter(a, p));
law set_filter_commutative(@Type T, @Set<T> a, @Fn<T, bool> p, @Fn<T, bool> q)
    proves (filter(filter(a, p), q) == filter(filter(a, q), p));
law set_filter_subset(@Type T, @Set<T> a, @Fn<T, bool> p, T x)
    proves (contains(filter(a, p), x) ==> contains(a, x));
