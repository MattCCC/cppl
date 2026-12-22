#!/usr/bin/env bash
# SPEC: SCHEMA-031 SCHEMA-085 SCHEMA-070 CXXTYPE-016
# The finite set Laws of <cppl/set_algebra.hpp>: membership of set_union,
# set_intersection, set_difference, insert, erase and filter; the lattice
# equations of union and intersection (commutative, associative, idempotent,
# absorptive, distributive); differences of unions; insert and erase; filter
# over the other constructions. Everything is proven for every element type,
# rechecked and erased; clients invoke the Laws by name at a rigid and at a
# scalar element type, and an invocation at other arguments is refused.
set -euo pipefail
cppl=$1
clang=$4
recheck=$5
root=$(cd "$(dirname "$0")/../.." && pwd)
header=$root/stdlib/include/cppl/set_algebra.hpp
mkdir -p "$3"
cd "$(mktemp -d "$3/sets.XXXXXXXX")"

laws=$(grep -c '^law ' "$header")
[[ $laws -ge 33 ]]

printf '#include <cppl/set_algebra.hpp>\n' > header.cpp
"$cppl" -std=c++20 -fsyntax-only -I"$root/stdlib/include" header.cpp --cppl-emit-evidence=header.ev \
    --cppl-emit-projection=header.ii --cppl-trust-report > header.report
grep -Eq '^Laws trusted: +0$' header.report
grep -Eq "^Laws proven: +$laws$" header.report
"$recheck" header.ev > header.log
grep -Fq "$laws proven assumption-free, 0 proven relative to trusted premises, 0 trusted, 0 rejected of $laws obligations," header.log
for name in set_union_contains set_intersection_contains set_difference_contains set_insert_contains \
            set_erase_contains set_filter_contains set_difference_self_excludes set_union_commutative \
            set_union_associative set_union_idempotent set_intersection_commutative set_intersection_associative \
            set_intersection_idempotent set_union_absorbs set_intersection_absorbs \
            set_intersection_distributes_union set_union_distributes_intersection set_difference_of_union \
            set_difference_twice set_intersection_difference set_insert_commutative set_insert_idempotent \
            set_insert_union set_erase_commutative set_erase_idempotent set_erase_insert set_erase_difference \
            set_filter_union set_filter_intersection set_filter_difference set_filter_idempotent \
            set_filter_commutative set_filter_subset; do
    grep -Fq "law proposition $((${#name})):$name " header.ev
done
if grep -Eq '@Type|@Fn|@Set|@Prop|law |lambda' header.ii; then exit 1; fi

# Clients invoke the Laws at a rigid element type, at integers and through a
# binding; the program erases to plain C++.
cat > client.cpp <<'CPP'
#include <cppl/set_algebra.hpp>
law client_reassociate(@Type T, @Set<T> a, @Set<T> b, @Set<T> c)
    proves (set_union(set_union(c, b), a) == set_union(c, set_union(b, a)))
{
    exact set_union_associative(T, c, b, a);
}
law client_integer_absorb(@Set<@Z> a, @Set<@Z> b)
    proves (set_intersection(a, set_union(a, b)) == a)
{
    exact set_intersection_absorbs(@Z, a, b);
}
law client_insert(@Type T, @Set<T> a, T x)
    proves (contains(insert(a, x), x))
{
    let m : contains(insert(a, x), x) <==> x == x || contains(a, x) = set_insert_contains(T, a, x, x);
}
int main() { return 7; }
CPP
"$cppl" -std=c++20 -I"$root/stdlib/include" client.cpp -o client --cppl-emit-evidence=client.ev \
    --cppl-emit-projection=client.ii --cppl-trust-report > client.report
grep -Eq '^Laws trusted: +0$' client.report
"$recheck" client.ev > client.log
for name in client_reassociate client_integer_absorb client_insert; do
    grep -Fq "law proposition $((${#name})):$name " client.ev
done
# The binding of client_insert adds the obligations of its written fact.
proven=$(grep -Eo '^Laws proven: +[0-9]+' client.report | grep -Eo '[0-9]+$')
[[ $proven -eq $((laws + 5)) ]]
[[ $(grep -c "law proposition 'client_insert'" client.log) -eq 3 ]]
grep -Fq "$proven proven assumption-free, 0 proven relative to trusted premises, 0 trusted, 0 rejected" client.log
status=0
./client || status=$?
test "$status" = 7
if grep -Eq '@Type|@Fn|@Set|law |lambda' client.ii; then exit 1; fi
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

# An invocation at arguments in another order states another equation.
cat > reordered.cpp <<'CPP'
#include <cppl/set_algebra.hpp>
law reordered(@Type T, @Set<T> a, @Set<T> b, @Set<T> c)
    proves (set_union(set_union(c, b), a) == set_union(c, set_union(b, a)))
{
    exact set_union_associative(T, a, b, c);
}
CPP
refuse reordered "mathematical declaration 'reordered': instantiated result differs from the requested goal"

# Damaged statements: union idempotence giving the empty difference, a second
# difference by an intersection, erase after insert without the element's
# absence, filter of a difference that subtracts the filtered set from the
# unfiltered one, membership of a union read as an intersection.
damage() {
    local name=$1 law=$2 from=$3 to=$4
    awk -v from="$from" -v to="$to" '$0 == from {print to; changed=1; next} {print} END {exit !changed}' \
        "$header" > "$name.hpp"
    printf '#include "%s.hpp"\n' "$name" > "$name.cpp"
    refuse "$name" "mathematical declaration '$law': typed Law is not proven"
}
damage idempotent set_union_idempotent '    proves (set_union(a, a) == a);' \
    '    proves (set_union(a, a) == set_difference(a, a));'
damage twice set_difference_twice \
    '    proves (set_difference(set_difference(a, b), c) == set_difference(a, set_union(b, c)));' \
    '    proves (set_difference(set_difference(a, b), c) == set_difference(a, set_intersection(b, c)));'
damage reinsert set_erase_insert '    proves (erase(insert(a, x), x) == erase(a, x));' \
    '    proves (erase(insert(a, x), x) == a);'
damage filtered set_filter_difference \
    '    proves (filter(set_difference(a, b), p) == set_difference(filter(a, p), b));' \
    '    proves (filter(set_difference(a, b), p) == set_difference(a, filter(b, p)));'
damage member set_union_contains \
    '    proves (contains(set_union(a, b), x) <==> contains(a, x) || contains(b, x));' \
    '    proves (contains(set_union(a, b), x) <==> contains(a, x) && contains(b, x));'
echo "sets: $laws Laws rechecked without assumptions"
