#!/usr/bin/env bash
# SPEC: SCHEMA-028 SCHEMA-031 SCHEMA-085 SCHEMA-076 CXXTYPE-016
# The finite map Laws of <cppl/map_algebra.hpp>: membership of put, erase and
# keys, guarded reads of put and erase, equality by keys and reads, put twice, erase after put, erase
# idempotent and commutative, keys of put and of erase. Each Law takes the
# equality decision of its key type and is proven once for every key type,
# rechecked and erased. Clients invoke the Laws at a rigid key type and at
# integer keys with the decision `decide(p == q)`; another decision, a read
# without its bound and a map over an undecided key type are refused.
set -euo pipefail
cppl=$1
clang=$4
recheck=$5
root=$(cd "$(dirname "$0")/../.." && pwd)
header=$root/stdlib/include/cppl/map_algebra.hpp
mkdir -p "$3"
cd "$(mktemp -d "$3/maps.XXXXXXXX")"

laws=$(grep -c '^law ' "$header")
[[ $laws -ge 16 ]]
# The commutativity proof also checks four local claims.
claims=$((laws + 4))

printf '#include <cppl/map_algebra.hpp>\n' > header.cpp
"$cppl" -std=c++20 -fsyntax-only -I"$root/stdlib/include" header.cpp --cppl-emit-evidence=header.ev \
    --cppl-emit-projection=header.ii --cppl-trust-report > header.report
grep -Eq '^Laws trusted: +0$' header.report
grep -Eq "^Laws proven: +$claims$" header.report
"$recheck" header.ev > header.log
grep -Fq "$claims proven assumption-free, 0 proven relative to trusted premises, 0 trusted, 0 rejected of $claims obligations," header.log
test "$(grep -c 'law proposition 19:map_put_commutative ' header.ev)" = 5
for name in map_put_contains map_erase_contains map_keys_contains map_put_read_same map_put_read_other \
            map_put_twice map_erase_put map_erase_idempotent map_erase_commutative map_keys_put map_keys_erase \
            map_erase_read map_equal_by_reads map_put_own_read map_put_erase; do
    grep -Fq "law proposition $((${#name})):$name " header.ev
done
if grep -Eq '@Type|@Fn|@Map|@Prop|law |lambda' header.ii; then exit 1; fi

# Substitute the first map's membership witness for the second map's.
sed '/:map_equal_by_reads /s/(at 0 (ref 3) (ref 4) (guard_witness 1))/(at 0 (ref 3) (ref 4) (guard_witness 0))/' \
    header.ev > wrong_guard.ev
if cmp -s header.ev wrong_guard.ev || "$recheck" wrong_guard.ev > wrong_guard.log 2>&1; then
    exit 1
fi
grep -Fq 'missing or mismatched membership proof' wrong_guard.log

# Substitute the first stored key for the arbitrary key in the proof.
sed '/:map_put_commutative /s/(focus 0 (direct 0) (instance 1 (ref 7)))/(focus 0 (direct 0) (instance 1 (ref 3)))/' \
    header.ev > fixed_key.ev
if cmp -s header.ev fixed_key.ev || "$recheck" fixed_key.ev > fixed_key.log 2>&1; then
    exit 1
fi

cat > client.cpp <<'CPP'
#include <cppl/map_algebra.hpp>
law client_integer_keys(@Map<@Z, @N> m, @Z k, @N v)
    proves (keys(put(m, k, v)) == insert(keys(m), k))
{
    exact map_keys_put(@Z, lambda(@Z p, @Z q){decide(p == q)}, m, k, v);
}
law client_rigid_keys(@Type K, @Fn<K, K, bool> c, @Map<K, @N> m, K k, @N v, @N w)
    expects (r : equality_decision(K, c))
    proves (put(put(m, k, v), k, w) == put(m, k, w))
{
    exact map_put_twice(K, c, m, k, v, w);
}
law generic_restore(@Type T, @Fn<T, T, bool> d, @Map<T, @N> m, T k)
    expects (e : equality_decision(T, d), h : contains(m, k))
    proves (put(m, k, m[k]) == m)
{
    exact map_put_own_read(T, d, m, k);
}
law integer_restore(@Map<@N, @N> m, @N k)
    expects (h : contains(m, k))
    proves (put(m, k, m[k]) == m)
{
    exact map_put_own_read(@N, lambda(@N p, @N q){decide(p == q)}, m, k);
}
law generic_insert(@Type T, @Fn<T,T,bool> c, @Map<T,@N> n, T j, @N w)
    expects (e : equality_decision(T, c))
    proves (put(erase(n,j),j,w) == put(n,j,w))
{
    exact map_put_erase(T, c, n, j, w);
}
law integer_insert(@Map<@N,@N> n, @N j, @N w)
    proves (put(erase(n,j),j,w) == put(n,j,w))
{
    exact map_put_erase(@N, lambda(@N x,@N y){decide(x==y)}, n, j, w);
}
law generic_swap(@Type T, @Fn<T,T,bool> c, @Map<T,@N> n, T i, T j, @N x, @N y)
    expects (e : equality_decision(T, c), neq : !(j == i))
    proves (put(put(n,i,x),j,y) == put(put(n,j,y),i,x))
{
    exact map_put_commutative(T, c, n, i, x, j, y);
}
law integer_swap(@Map<@N,@N> n, @N i, @N j, @N x, @N y)
    expects (neq : !(j == i))
    proves (put(put(n,i,x),j,y) == put(put(n,j,y),i,x))
{
    exact map_put_commutative(@N, lambda(@N p,@N q){decide(p==q)}, n, i, x, j, y);
}
law client_equal(@Type K, @Fn<K, K, bool> c, @Map<K, @N> a, @Map<K, @N> b)
    expects (e : equality_decision(K, c),
             domain : forall(K i){contains(a, i) <==> contains(b, i)},
             same : forall(K i){contains(a, i) && contains(b, i) ==> a[i] == b[i]})
    proves (a == b)
{
    exact map_equal_by_reads(K, c, a, b);
}
law client_reordered(@Map<@N, @Z> a, @Map<@N, @Z> b)
    expects (ab : forall(@N i){contains(a, i) ==> contains(b, i)},
             ba : forall(@N i){contains(b, i) ==> contains(a, i)},
             same : forall(@N i){contains(b, i) && contains(a, i) ==> a[i] == b[i]})
    proves (b == a);
int main() { return 7; }
CPP
"$cppl" -std=c++20 -I"$root/stdlib/include" client.cpp -o client --cppl-emit-evidence=client.ev \
    --cppl-emit-projection=client.ii --cppl-trust-report > client.report
grep -Eq '^Laws trusted: +0$' client.report
"$recheck" client.ev > client.log
for name in client_integer_keys client_rigid_keys client_equal client_reordered generic_restore integer_restore \
            generic_insert integer_insert generic_swap integer_swap; do
    grep -Fq "law proposition $((${#name})):$name " client.ev
done
proven=$(grep -Eo '^Laws proven: +[0-9]+' client.report | grep -Eo '[0-9]+$')
[[ $proven -eq $((claims + 10)) ]]
grep -Fq "$proven proven assumption-free, 0 proven relative to trusted premises, 0 trusted, 0 rejected" client.log
status=0
./client || status=$?
test "$status" = 7
if grep -Eq '@Type|@Fn|@Map|law |lambda' client.ii; then exit 1; fi
"$clang" -std=c++20 -x c++-cpp-output client.ii -o native
status=0
./native || status=$?
test "$status" = 7

refuse() {
    local name=$1 reason=$2
    if "$cppl" -std=c++20 -fsyntax-only -I"$root/stdlib/include" "$name.cpp" --cppl-emit-evidence="$name.ev" \
        > "$name.out" 2> "$name.err"; then
        exit 1
    fi
    grep -Fq "$reason" "$name.err"
    test ! -s "$name.ev"
}

# An order is no equality decision, so the premise of the Law is not met.
cat > ordered.cpp <<'CPP'
#include <cppl/map_algebra.hpp>
law client_ordered_keys(@Map<@Z, @N> m, @Z k, @N v)
    proves (keys(put(m, k, v)) == insert(keys(m), k))
{
    exact map_keys_put(@Z, lambda(@Z p, @Z q){decide(p <= q)}, m, k, v);
}
CPP
refuse ordered "law 'client_ordered_keys' is not proven"
# A read of a construction owes its bound; keys are observed only under a
# decision.
cat > unguarded.cpp <<'CPP'
#include <cppl/map_algebra.hpp>
law unguarded(@Type K, @Fn<K, K, bool> d, @Map<K, @N> m, K k, @N v)
    expects (e : equality_decision(K, d))
    proves (put(m, k, v)[k] == v);
CPP
refuse unguarded "SCHEMA-085"
cat > wrong_key.cpp <<'CPP'
#include <cppl/map_algebra.hpp>
law wrong_key(@Type T, @Fn<T, T, bool> d, @Map<T, @N> m, T k, T j)
    expects (e : equality_decision(T, d), h : contains(m, j), g : contains(m, k))
    proves (put(m, k, m[j]) == m);
CPP
refuse wrong_key "mathematical declaration 'wrong_key': typed Law is not proven"
cat > same_key.cpp <<'CPP'
#include <cppl/map_algebra.hpp>
law same_key(@Type T, @Fn<T,T,bool> c, @Map<T,@N> n, T i, @N x, @N y)
    expects (e : equality_decision(T, c))
    proves (put(put(n,i,x),i,y) == put(put(n,i,y),i,x))
{
    exact map_put_commutative(T, c, n, i, x, i, y);
}
CPP
refuse same_key "mathematical declaration 'same_key': typed Law is not proven"

# The reflected decision supplies the split only. Check both orders, and
# preserve the obligation under the negative guard.
cat > guarded.cpp <<'CPP'
law guarded(@Prop Q,@Type T,@Fn<T,@Prop> p,@Fn<T,bool> d,T x)
    expects(holds(d(x)) <==> p(x),!p(x) ==> Q)
    proves(p(x) || (!p(x) && Q));
law swapped(@Prop Q,@Type T,@Fn<T,@Prop> p,@Fn<T,bool> d,T x)
    expects(holds(d(x)) <==> p(x),!p(x) ==> Q)
    proves((!p(x) && Q) || p(x));
CPP
"$cppl" -std=c++20 -fsyntax-only guarded.cpp --cppl-emit-evidence=guarded.ev
"$recheck" guarded.ev > guarded.log
grep -Fq '2 proven assumption-free, 0 proven relative to trusted premises, 0 trusted, 0 rejected' guarded.log
sed 's/,!p(x) ==> Q//g' guarded.cpp > no_consequence.cpp
refuse no_consequence "typed Law is not proven"
sed 's/<==>/==>/g' guarded.cpp > no_reflection.cpp
refuse no_reflection "typed Law is not proven"
sed 's/!p(x) ==> Q/p(x) ==> Q/g' guarded.cpp > opposite.cpp
refuse opposite "typed Law is not proven"
cat > undecided.cpp <<'CPP'
law undecided(@Type K, @Map<K, @N> m, K k, @N v) proves (keys(put(m, k, v)) == insert(keys(m), k));
CPP
refuse undecided "mathematical declaration 'undecided': missing reflected key equality"

# Agreement at common keys permits disjoint domains. One inclusion
# still leaves extra keys possible in the second map.
cat > one_way.cpp <<'CPP'
law one_way(@Map<@N, @Z> a, @Map<@N, @Z> b)
    expects (ab : forall(@N i){contains(a, i) ==> contains(b, i)},
             same : forall(@N i){contains(a, i) && contains(b, i) ==> a[i] == b[i]})
    proves (a == b);
CPP
refuse one_way "mathematical declaration 'one_way': typed Law is not proven"
cat > restricted.cpp <<'CPP'
law restricted(@Map<@N, @Z> a, @Map<@N, @Z> b)
    expects (domain : forall(@N i){contains(a, i) <==> contains(b, i)},
             same : forall(@N i){contains(a, i) && contains(b, i) && i < @N(5) ==> a[i] == b[i]})
    proves (a == b);
CPP
refuse restricted "mathematical declaration 'restricted': typed Law is not proven"
cat > unrelated.cpp <<'CPP'
law unrelated(@Map<@N, @Z> a, @Map<@N, @Z> b, @Map<@N, @Z> c)
    expects (domain : forall(@N i){contains(a, i) <==> contains(b, i)},
             same : forall(@N i){contains(a, i) && contains(c, i) ==> a[i] == c[i]})
    proves (a == b);
CPP
refuse unrelated "mathematical declaration 'unrelated': typed Law is not proven"

# Damaged statements: put twice keeps the first value, erase after put keeps
# the map, a read at another key loses that the keys differ.
damage() {
    local name=$1 law=$2 from=$3 to=$4
    awk -v from="$from" -v to="$to" '$0 == from {print to; changed=1; next} {print} END {exit !changed}' \
        "$header" > "$name.hpp"
    printf '#include "%s.hpp"\n' "$name" > "$name.cpp"
    refuse "$name" "mathematical declaration '$law': typed Law is not proven"
}
damage first map_put_twice '    proves (put(put(m, k, v), k, w) == put(m, k, w));' \
    '    proves (put(put(m, k, v), k, w) == put(m, k, v));'
damage kept map_erase_put '    proves (erase(put(m, k, v), k) == erase(m, k));' \
    '    proves (erase(put(m, k, v), k) == m);'
damage other map_put_read_other '    expects (e : equality_decision(K, d), h : contains(m, j), o : !(j == k))' \
    '    expects (e : equality_decision(K, d), h : contains(m, j))'
echo "maps: $laws Laws and $claims proof obligations rechecked without assumptions"
