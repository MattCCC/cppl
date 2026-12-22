#!/usr/bin/env bash
# SPEC: SCHEMA-028 SCHEMA-031 SCHEMA-085 SCHEMA-076 CXXTYPE-016
# The finite map Laws of <cppl/map_algebra.hpp>: membership of put, erase and
# keys, reads of put under membership, put twice, erase after put, erase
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
[[ $laws -ge 11 ]]

printf '#include <cppl/map_algebra.hpp>\n' > header.cpp
"$cppl" -std=c++20 -fsyntax-only -I"$root/stdlib/include" header.cpp --cppl-emit-evidence=header.ev \
    --cppl-emit-projection=header.ii --cppl-trust-report > header.report
grep -Eq '^Laws trusted: +0$' header.report
grep -Eq "^Laws proven: +$laws$" header.report
"$recheck" header.ev > header.log
grep -Fq "$laws proven assumption-free, 0 proven relative to trusted premises, 0 trusted, 0 rejected of $laws obligations," header.log
for name in map_put_contains map_erase_contains map_keys_contains map_put_read_same map_put_read_other \
            map_put_twice map_erase_put map_erase_idempotent map_erase_commutative map_keys_put map_keys_erase; do
    grep -Fq "law proposition $((${#name})):$name " header.ev
done
if grep -Eq '@Type|@Fn|@Map|@Prop|law |lambda' header.ii; then exit 1; fi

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
int main() { return 7; }
CPP
"$cppl" -std=c++20 -I"$root/stdlib/include" client.cpp -o client --cppl-emit-evidence=client.ev \
    --cppl-emit-projection=client.ii --cppl-trust-report > client.report
grep -Eq '^Laws trusted: +0$' client.report
"$recheck" client.ev > client.log
for name in client_integer_keys client_rigid_keys; do
    grep -Fq "law proposition $((${#name})):$name " client.ev
done
proven=$(grep -Eo '^Laws proven: +[0-9]+' client.report | grep -Eo '[0-9]+$')
[[ $proven -eq $((laws + 2)) ]]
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
cat > undecided.cpp <<'CPP'
law undecided(@Type K, @Map<K, @N> m, K k, @N v) proves (keys(put(m, k, v)) == insert(keys(m), k));
CPP
refuse undecided "mathematical declaration 'undecided': missing reflected key equality"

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
echo "maps: $laws Laws rechecked without assumptions"
