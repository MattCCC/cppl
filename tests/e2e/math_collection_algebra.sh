#!/usr/bin/env bash
# SPEC: CXXTYPE-006 CXXTYPE-016 SCHEMA-030 SCHEMA-067 SCHEMA-070 SCHEMA-074
# The collection Laws of <cppl/collection_algebra.hpp>: finite sets under
# operations specified by membership are a distributive lattice and a union
# monoid through the abstract order Laws of <cppl/algebra.hpp>, sequences are
# equal by length and elements, and clients reach both through one abstract
# Law by ordinary invocation. Everything is proven, rechecked and erased.
set -euo pipefail
cppl=$1
clang=$4
recheck=$5
root=$(cd "$(dirname "$0")/../.." && pwd)
header=$root/stdlib/include/cppl/collection_algebra.hpp
mkdir -p "$3"
cd "$(mktemp -d "$3/collections.XXXXXXXX")"

laws=$(grep -c '^law ' "$header")
[[ $laws -ge 20 ]]

printf '#include <cppl/collection_algebra.hpp>\n' > header.cpp
"$cppl" -std=c++20 -fsyntax-only -I"$root/stdlib/include" header.cpp --cppl-emit-evidence=header.ev \
    --cppl-emit-projection=header.ii --cppl-trust-report > header.report
grep -Eq '^Laws trusted: +0$' header.report
"$recheck" header.ev > header.log
total=$(grep -Eo '^Laws proven: +[0-9]+' header.report | grep -Eo '[0-9]+$')
grep -Fq "$total proven assumption-free, 0 proven relative to trusted premises, 0 trusted, 0 rejected of $total obligations," header.log
for name in set_extensional set_subset_partial_order set_union_join set_intersection_meet set_lattice \
            set_union_monoid set_subset_union set_distributive_lattice set_difference_union seq_extensional \
            seq_equal_by_reads seq_empty_unique seq_length_equivalence order_lattice join_associative; do
    grep -Fq "law proposition $((${#name})):$name " header.ev
done
if grep -Eq '@def|@Type|@Fn|@Prop|@Set|@Seq|law |lambda' header.ii; then exit 1; fi

# One abstract Law, order_transitive, proves a statement about sets (through
# the lattice of union and intersection) and one about sequences; the union
# monoid gives reassociation; sequence extensionality closes an equality.
cat > client.cpp <<'CPP'
#include <cppl/collection_algebra.hpp>
law client_union_reassociate(@Fn<@Set<@Z>,@Set<@Z>,@Set<@Z>> u,@Set<@Z> e,@Set<@Z> a,@Set<@Z> b,@Set<@Z> c,@Set<@Z> d)
    expects(hu : union_operation(u),z : empty_set(e)) proves(u(u(u(a,b),c),d)==u(a,u(b,u(c,d))))
{
    let m = set_union_monoid(u,e);
    exact semigroup_reassociate(@Set<@Z>,u,a,b,c,d);
}
law client_set_order(@Fn<@Set<@Z>,@Set<@Z>,@Set<@Z>> i,@Fn<@Set<@Z>,@Set<@Z>,@Set<@Z>> u,@Set<@Z> a,@Set<@Z> b,@Set<@Z> c)
    expects(hi : intersection_operation(i),hu : union_operation(u),x : i(a,b)==a,y : i(b,c)==b) proves(i(a,c)==a)
{
    let l = set_lattice(i,u);
    let o = lattice_order(@Set<@Z>,i,u);
    exact order_transitive(@Set<@Z>,lambda(@Set<@Z> p,@Set<@Z> q){i(p,q)==p},a,b,c);
}
law client_seq_order(@Seq<@Z> s,@Seq<@Z> t,@Seq<@Z> w)
    expects(x : size(s)==size(t),y : size(t)==size(w)) proves(size(s)==size(w))
{
    let o = seq_length_equivalence(@Z);
    exact order_transitive(@Seq<@Z>,lambda(@Seq<@Z> p,@Seq<@Z> q){size(p)==size(q)},s,t,w);
}
law client_seq_equal(@Seq<@Z> s,@Seq<@Z> t)
    expects(n : size(s)==size(t),h : forall(@N i){branch(i < size(s),u,at(s,i,u),@Z(0)) == branch(i < size(t),v,at(t,i,v),@Z(0))})
    proves(s==t)
{
    exact seq_extensional(@Z,s,t,@Z(0));
}
law client_reads(@Type T,@Fn<@N,@Seq<T>> f,@N a,@N b)
    expects(n : size(f(a)) == size(f(b)),
            h : forall(@N i){i < size(f(a)) && i < size(f(b)) ==> f(a)[i] == f(b)[i]})
    proves(f(a) == f(b))
{
    exact seq_equal_by_reads(T,f(a),f(b));
}
law client_empty(@Type T,@Seq<T> s,@Seq<T> t)
    expects(a : size(s) == @N(0),b : size(t) == @N(0))
    proves(t == s)
{
    exact seq_empty_unique(T,t,s);
}
int main() { return 7; }
CPP
"$cppl" -std=c++20 -I"$root/stdlib/include" client.cpp -o client --cppl-emit-evidence=client.ev \
    --cppl-emit-projection=client.ii --cppl-trust-report > client.report
grep -Eq '^Laws trusted: +0$' client.report
"$recheck" client.ev > client.log
for name in client_union_reassociate client_set_order client_seq_order client_seq_equal client_reads client_empty; do
    grep -Fq "law proposition $((${#name})):$name " client.ev
done
proven=$(grep -Eo '^Laws proven: +[0-9]+' client.report | grep -Eo '[0-9]+$')
[[ $proven -gt $total ]]
grep -Fq "$proven proven assumption-free, 0 proven relative to trusted premises, 0 trusted, 0 rejected" client.log
status=0
./client || status=$?
test "$status" = 7
if grep -Eq '@def|@Type|@Set|@Seq|law |lambda' client.ii; then exit 1; fi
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

# A damaged membership Law and a weakened union specification are refused.
sed 's/^    proves (contains(u(a, b), k) <==> contains(a, k) || contains(b, k));$/    proves (contains(u(a, b), k) <==> contains(a, k) \&\& contains(b, k));/' \
    "$header" > damaged.hpp
if cmp -s "$header" damaged.hpp; then exit 1; fi
printf '#include "damaged.hpp"\n' > damaged.cpp
refuse damaged "mathematical declaration 'set_union_member': typed Law is not proven"
sed 's/^          contains(u(a, b), k) <==> contains(a, k) || contains(b, k)$/          contains(u(a, b), k) ==> contains(a, k) || contains(b, k)/' \
    "$header" > weakened.hpp
if cmp -s "$header" weakened.hpp; then exit 1; fi
printf '#include "weakened.hpp"\n' > weakened.cpp
refuse weakened 'typed Law is not proven'

# Intersection is not a union: the specification premise is owed and fails.
cat > wrong.cpp <<'CPP'
#include <cppl/collection_algebra.hpp>
law wrong(@Fn<@Set<@Z>,@Set<@Z>,@Set<@Z>> i,@Set<@Z> a,@Set<@Z> b,@Z k)
    expects(hi : intersection_operation(i),x : contains(a,k)) proves(contains(i(a,b),k))
{
    let m = set_union_member(i,a,b,k);
}
CPP
refuse wrong "mathematical declaration 'wrong': typed Law is not proven"

# Equal elements alone do not make sequences equal: the lengths are owed.
cat > lengths.cpp <<'CPP'
#include <cppl/collection_algebra.hpp>
law lengths(@Seq<@Z> s,@Seq<@Z> t)
    expects(h : forall(@N i){branch(i < size(s),u,at(s,i,u),@Z(0)) == branch(i < size(t),v,at(t,i,v),@Z(0))})
    proves(s==t)
{
    exact seq_extensional(@Z,s,t,@Z(0));
}
CPP
refuse lengths 'not proven'

cat > missing_length.cpp <<'CPP'
#include <cppl/collection_algebra.hpp>
law missing_length(@Type T,@Seq<T> s,@Seq<T> t)
    expects(h : forall(@N i){i < size(s) && i < size(t) ==> s[i] == t[i]})
    proves(s == t)
{
    exact seq_equal_by_reads(T,s,t);
}
CPP
refuse missing_length 'not proven'
sed 's/b : size(t) == @N(0)/b : size(s) == @N(0)/' "$header" > repeated.hpp
printf '#include "repeated.hpp"\n' > repeated.cpp
refuse repeated "mathematical declaration 'seq_empty_unique': typed Law is not proven"

# Altered evidence: one lemma reference of a written body is redirected.
awk '!edited {edited=sub(/\(lemma 2 /,"(lemma 3 ")} {print}' header.ev > edited.ev
if cmp -s header.ev edited.ev; then exit 1; fi
status=0
"$recheck" edited.ev > edited.log 2>&1 || status=$?
test "$status" != 0
if grep -Fq "$total proven assumption-free" edited.log; then exit 1; fi
echo "collections: $laws Laws, $total obligations rechecked without assumptions"
