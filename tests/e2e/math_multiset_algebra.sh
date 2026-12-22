#!/usr/bin/env bash
# SPEC: SCHEMA-028 SCHEMA-030 SCHEMA-031 SCHEMA-067 SCHEMA-070 SCHEMA-074
# The multiset Laws of <cppl/multiset_algebra.hpp>: counts of finite maps,
# the sub-multiset preorder (antisymmetric up to the same counts), the
# equivalence of the same counts, and sums specified by their counts are
# commutative, associative, have the empty multiset as identity, are monotone
# and cancel, all up to the same counts. Clients reach the order through the
# abstract Laws of <cppl/algebra.hpp>. Everything is proven, rechecked and
# erased.
set -euo pipefail
cppl=$1
clang=$4
recheck=$5
root=$(cd "$(dirname "$0")/../.." && pwd)
header=$root/stdlib/include/cppl/multiset_algebra.hpp
mkdir -p "$3"
cd "$(mktemp -d "$3/multisets.XXXXXXXX")"

laws=$(grep -c '^law ' "$header")
[[ $laws -ge 24 ]]

printf '#include <cppl/multiset_algebra.hpp>\n' > header.cpp
"$cppl" -std=c++20 -fsyntax-only -I"$root/stdlib/include" header.cpp --cppl-emit-evidence=header.ev \
    --cppl-emit-projection=header.ii --cppl-trust-report > header.report
grep -Eq '^Laws trusted: +0$' header.report
"$recheck" header.ev > header.log
total=$(grep -Eo '^Laws proven: +[0-9]+' header.report | grep -Eo '[0-9]+$')
grep -Fq "$total proven assumption-free, 0 proven relative to trusted premises, 0 trusted, 0 rejected of $total obligations," header.log
for name in submultiset_preorder submultiset_antisymmetric same_counts_equivalence same_counts_submultiset \
            multiset_sum_commutative multiset_sum_associative multiset_sum_identity multiset_sum_monotone \
            multiset_sum_cancel multiset_sum_upper; do
    grep -Fq "law proposition $((${#name})):$name " header.ev
done
if grep -Eq '@def|@Type|@Fn|@Prop|@Map|law |lambda' header.ii; then exit 1; fi

# The abstract order and equivalence Laws hold of multisets by invocation.
cat > client.cpp <<'CPP'
#include <cppl/multiset_algebra.hpp>
law client_submultiset_chain(@Map<@Z,@N> a,@Map<@Z,@N> b,@Map<@Z,@N> c)
    expects(x : submultiset(a,b),y : submultiset(b,c)) proves(submultiset(a,c))
{
    let p = submultiset_preorder();
    exact order_transitive((@Map<@Z,@N>),lambda(@Map<@Z,@N> u,@Map<@Z,@N> v){submultiset(u,v)},a,b,c);
}
law client_same_counts(@Map<@Z,@N> a,@Map<@Z,@N> b,@Map<@Z,@N> c)
    expects(h : same_counts(a,b)) proves(same_counts(a,c) <==> same_counts(b,c))
{
    let e = same_counts_equivalence();
    exact equivalence_related((@Map<@Z,@N>),lambda(@Map<@Z,@N> u,@Map<@Z,@N> v){same_counts(u,v)},a,b,c);
}
law client_sum_grows(@Fn<@Map<@Z,@N>,@Map<@Z,@N>,@Map<@Z,@N>> s,@Map<@Z,@N> a,@Map<@Z,@N> b,@Map<@Z,@N> c)
    expects(h : multiset_sum(s),x : submultiset(a,b)) proves(submultiset(a,s(b,c)))
{
    let m = multiset_sum_upper(s,b,c);
    let p = submultiset_preorder();
    exact order_transitive((@Map<@Z,@N>),lambda(@Map<@Z,@N> u,@Map<@Z,@N> v){submultiset(u,v)},a,b,s(b,c));
}
int main() { return 7; }
CPP
"$cppl" -std=c++20 -I"$root/stdlib/include" client.cpp -o client --cppl-emit-evidence=client.ev \
    --cppl-emit-projection=client.ii --cppl-trust-report > client.report
grep -Eq '^Laws trusted: +0$' client.report
"$recheck" client.ev > client.log
for name in client_submultiset_chain client_same_counts client_sum_grows; do
    grep -Fq "law proposition $((${#name})):$name " client.ev
done
proven=$(grep -Eo '^Laws proven: +[0-9]+' client.report | grep -Eo '[0-9]+$')
[[ $proven -gt $total ]]
grep -Fq "$proven proven assumption-free, 0 proven relative to trusted premises, 0 trusted, 0 rejected" client.log
status=0
./client || status=$?
test "$status" = 7
if grep -Eq '@def|@Type|@Map|law |lambda' client.ii; then exit 1; fi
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

# A sum whose counts are not added is not commutative by this Law.
sed 's/^          count(s(a, b), x) == count(a, x) + count(b, x)$/          count(s(a, b), x) <= count(a, x) + count(b, x)/' \
    "$header" > weakened.hpp
if cmp -s "$header" weakened.hpp; then exit 1; fi
printf '#include "weakened.hpp"\n' > weakened.cpp
refuse weakened "law 'multiset_sum_count' is not proven"

# A reversed cancellation Law no longer gives the sub-multiset its invoker
# states, and the reversed order of counts is not proven on its own.
sed 's/^    proves (count(a, x) <= count(b, x));$/    proves (count(b, x) <= count(a, x));/' "$header" > damaged.hpp
if cmp -s "$header" damaged.hpp; then exit 1; fi
printf '#include "damaged.hpp"\n' > damaged.cpp
refuse damaged "mathematical declaration 'multiset_sum_cancel': instantiated result differs from the requested goal"
cat > reversed.cpp <<'CPP'
#include <cppl/multiset_algebra.hpp>
law reversed(@Map<@Z,@N> a,@Map<@Z,@N> b,@Map<@Z,@N> c,@Map<@Z,@N> ac,@Map<@Z,@N> bc,@Z x)
    expects(o : count(ac,x) <= count(bc,x),p : count(ac,x) == count(a,x) + count(c,x),
            q : count(bc,x) == count(b,x) + count(c,x))
    proves(count(b,x) <= count(a,x));
CPP
refuse reversed "law 'reversed' is not proven"

# Sub-multisets both ways have the same counts, not the same map.
cat > maps.cpp <<'CPP'
#include <cppl/multiset_algebra.hpp>
law maps(@Map<@Z,@N> a,@Map<@Z,@N> b) expects(x : submultiset(a,b),y : submultiset(b,a)) proves(a == b);
CPP
refuse maps "mathematical declaration 'maps': typed Law is not proven"

# A sum is not below either operand.
cat > below.cpp <<'CPP'
#include <cppl/multiset_algebra.hpp>
law below(@Fn<@Map<@Z,@N>,@Map<@Z,@N>,@Map<@Z,@N>> s,@Map<@Z,@N> a,@Map<@Z,@N> b)
    expects(h : multiset_sum(s)) proves(submultiset(s(a,b),a));
CPP
refuse below "law 'below' is not proven"

# Altered evidence: one lemma reference of a written body is redirected.
awk '!edited {edited=sub(/\(lemma 2 /,"(lemma 3 ")} {print}' header.ev > edited.ev
if cmp -s header.ev edited.ev; then exit 1; fi
status=0
"$recheck" edited.ev > edited.log 2>&1 || status=$?
test "$status" != 0
if grep -Fq "$total proven assumption-free" edited.log; then exit 1; fi
echo "multisets: $laws Laws, $total obligations rechecked without assumptions"
