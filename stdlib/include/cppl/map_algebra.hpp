// Laws of the finite map constructions put, erase and keys (SPEC.md
// SCHEMA-028, SCHEMA-031, SCHEMA-085, CXXTYPE-016). A map over a key type K
// observes its keys only under an equality decision of K, which each Law
// takes as `d` with `equality_decision(K, d)`; a scalar key type supplies
// `lambda(@Z p, @Z q){decide(p == q)}`. Values are counts (`@N`), the value
// type admitted over every key type. A construction is observed through
// membership, reads under membership and extensional equality, so each Law
// is proven once for every key type. All of it erases.
#pragma once

@def equality_decision(@Type K, @Fn<K, K, bool> d) : @Prop = forall(K p, K q) { holds(d(p, q)) <==> p == q };

law map_put_contains(@Type K, @Fn<K, K, bool> d, @Map<K, @N> m, K k, @N v, K j)
    expects (e : equality_decision(K, d))
    proves (contains(put(m, k, v), j) <==> j == k || contains(m, j));
law map_erase_contains(@Type K, @Fn<K, K, bool> d, @Map<K, @N> m, K k, K j)
    expects (e : equality_decision(K, d))
    proves (contains(erase(m, k), j) <==> !(j == k) && contains(m, j));
law map_keys_contains(@Type K, @Fn<K, K, bool> d, @Map<K, @N> m, K k)
    expects (e : equality_decision(K, d))
    proves (contains(keys(m), k) <==> contains(m, k));
law map_put_read_same(@Type K, @Fn<K, K, bool> d, @Map<K, @N> m, K k, @N v)
    expects (e : equality_decision(K, d))
    proves (contains(put(m, k, v), k) ==> put(m, k, v)[k] == v);
law map_put_read_other(@Type K, @Fn<K, K, bool> d, @Map<K, @N> m, K k, @N v, K j)
    expects (e : equality_decision(K, d), h : contains(m, j), o : !(j == k))
    proves (contains(put(m, k, v), j) ==> put(m, k, v)[j] == m[j]);

law map_put_twice(@Type K, @Fn<K, K, bool> d, @Map<K, @N> m, K k, @N v, @N w)
    expects (e : equality_decision(K, d))
    proves (put(put(m, k, v), k, w) == put(m, k, w));
law map_put_own_read(@Type K, @Fn<K, K, bool> d, @Map<K, @N> m, K k)
    expects (e : equality_decision(K, d), h : contains(m, k))
    proves (put(m, k, m[k]) == m);
law map_put_erase(@Type K, @Fn<K, K, bool> d, @Map<K, @N> m, K k, @N v)
    expects (e : equality_decision(K, d))
    proves (put(erase(m, k), k, v) == put(m, k, v));
law map_put_commutative(@Type K, @Fn<K, K, bool> d, @Map<K, @N> m, K k, @N v, K j, @N w)
    expects (e : equality_decision(K, d), o : !(j == k))
    proves (put(put(m, k, v), j, w) == put(put(m, j, w), k, v))
{
    let distinct : forall(K i){i == j ==> !(i == k)} = {
        assume first : i == j;
        assume second : i == k;
        let same : j == k = { }
        exact o;
    }
}
law map_erase_put(@Type K, @Fn<K, K, bool> d, @Map<K, @N> m, K k, @N v)
    expects (e : equality_decision(K, d))
    proves (erase(put(m, k, v), k) == erase(m, k));
law map_erase_idempotent(@Type K, @Fn<K, K, bool> d, @Map<K, @N> m, K k)
    expects (e : equality_decision(K, d))
    proves (erase(erase(m, k), k) == erase(m, k));
law map_erase_commutative(@Type K, @Fn<K, K, bool> d, @Map<K, @N> m, K k, K j)
    expects (e : equality_decision(K, d))
    proves (erase(erase(m, k), j) == erase(erase(m, j), k));
law map_keys_put(@Type K, @Fn<K, K, bool> d, @Map<K, @N> m, K k, @N v)
    expects (e : equality_decision(K, d))
    proves (keys(put(m, k, v)) == insert(keys(m), k));
law map_keys_erase(@Type K, @Fn<K, K, bool> d, @Map<K, @N> m, K k)
    expects (e : equality_decision(K, d))
    proves (keys(erase(m, k)) == erase(keys(m), k));

law map_erase_read(@Type K, @Fn<K, K, bool> d, @Map<K, @N> m, K k, K j)
    expects (e : equality_decision(K, d), h : contains(m, j), g : contains(erase(m, k), j))
    proves (at(erase(m, k), j, g) == m[j]);
law map_equal_by_reads(@Type K, @Fn<K, K, bool> d, @Map<K, @N> m, @Map<K, @N> n)
    expects (e : equality_decision(K, d),
             keys_match : forall(K k){contains(m, k) <==> contains(n, k)},
             reads : forall(K k){contains(m, k) && contains(n, k) ==> m[k] == n[k]})
    proves (m == n);
