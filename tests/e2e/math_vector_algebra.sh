#!/usr/bin/env bash
# SPEC: SCHEMA-030 SCHEMA-031 SCHEMA-067 SCHEMA-070 SCHEMA-074 SCHEMA-076 CXXTYPE-016
# The vector Laws of <cppl/vector_algebra.hpp>: sized vectors under pointwise
# operations inherit the semigroup, monoid, group, ring and lattice structure
# of their elements, proven once for every element structure and dimension.
# Clients reach integer and natural vectors through those Laws and the
# abstract Laws of <cppl/algebra.hpp> by ordinary invocation. Everything is
# proven, rechecked and erased.
set -euo pipefail
cppl=$1
clang=$4
recheck=$5
root=$(cd "$(dirname "$0")/../.." && pwd)
header=$root/stdlib/include/cppl/vector_algebra.hpp
mkdir -p "$3"
cd "$(mktemp -d "$3/vectors.XXXXXXXX")"

laws=$(grep -c '^law ' "$header")
[[ $laws -ge 46 ]]

printf '#include <cppl/vector_algebra.hpp>\n' > header.cpp
"$cppl" -std=c++20 -fsyntax-only -I"$root/stdlib/include" header.cpp --cppl-emit-evidence=header.ev \
    --cppl-emit-projection=header.ii --cppl-trust-report > header.report
grep -Eq '^Laws trusted: +0$' header.report
"$recheck" header.ev > header.log
total=$(grep -Eo '^Laws proven: +[0-9]+' header.report | grep -Eo '[0-9]+$')
grep -Fq "$total proven assumption-free, 0 proven relative to trusted premises, 0 trusted, 0 rejected of $total obligations," header.log
for name in vector_extensional vector_constant_equal pointwise_associative pointwise_commutative pointwise_identity \
            pointwise_inverse pointwise_distributive pointwise_absorptive pointwise_semigroup pointwise_monoid \
            pointwise_commutative_monoid pointwise_group pointwise_abelian_group pointwise_ring pointwise_lattice \
            pointwise_distributive_lattice vector_equal_by_reads vector_empty_unique; do
    grep -Fq "law proposition $((${#name})):$name " header.ev
done
if grep -Eq '@def|@Type|@Fn|@Prop|@Sized|law |lambda' header.ii; then exit 1; fi

# Integer vectors are an abelian group and a ring, natural vectors a
# commutative monoid, each through the one pointwise Law; the abstract group
# and ring Laws then hold of vectors without a second proof.
cat > client.cpp <<'CPP'
#include <cppl/vector_algebra.hpp>
law client_vector_group(@N n,@Fn<@Sized<@Z,n>,@Sized<@Z,n>,@Sized<@Z,n>> p,@Fn<@Sized<@Z,n>,@Sized<@Z,n>> q,@Sized<@Z,n> z)
    expects(h : pointwise(@Z,n,lambda(@Z a,@Z b){a+b},p),m : pointwise_unary(@Z,n,lambda(@Z a){@Z(0)-a},q),
            c : constant_vector(@Z,n,@Z(0),z))
    proves(abelian_group(@Sized<@Z,n>,p,z,q))
{
    let g = integer_additive_group();
    exact pointwise_abelian_group(@Z,n,lambda(@Z a,@Z b){a+b},p,@Z(0),lambda(@Z a){@Z(0)-a},q,z);
}
law client_vector_cancel(@N n,@Fn<@Sized<@Z,n>,@Sized<@Z,n>,@Sized<@Z,n>> p,@Fn<@Sized<@Z,n>,@Sized<@Z,n>> q,@Sized<@Z,n> z,
                         @Sized<@Z,n> a,@Sized<@Z,n> b,@Sized<@Z,n> c)
    expects(h : pointwise(@Z,n,lambda(@Z x,@Z y){x+y},p),m : pointwise_unary(@Z,n,lambda(@Z x){@Z(0)-x},q),
            k : constant_vector(@Z,n,@Z(0),z),e : p(a,b) == p(a,c))
    proves(b == c)
{
    let g = client_vector_group(n,p,q,z);
    exact group_cancel_left((@Sized<@Z,n>),p,z,q,a,b,c);
}
law client_natural_monoid(@N n,@Fn<@Sized<@N,n>,@Sized<@N,n>,@Sized<@N,n>> p,@Sized<@N,n> z)
    expects(h : pointwise(@N,n,lambda(@N a,@N b){a*b},p),c : constant_vector(@N,n,@N(1),z))
    proves(commutative_monoid(@Sized<@N,n>,p,z))
{
    let g = natural_multiplicative_monoid();
    exact pointwise_commutative_monoid(@N,n,lambda(@N a,@N b){a*b},p,@N(1),z);
}
law client_integer_ring() proves(ring(@Z,lambda(@Z a,@Z b){a+b},lambda(@Z a,@Z b){a*b},lambda(@Z a){@Z(0)-a},@Z(0),@Z(1)))
{
    let g = integer_additive_group();
    let m = integer_multiplicative_monoid();
    let d = integer_distributive();
}
law client_vector_ring(@N n,@Fn<@Sized<@Z,n>,@Sized<@Z,n>,@Sized<@Z,n>> pa,@Fn<@Sized<@Z,n>,@Sized<@Z,n>,@Sized<@Z,n>> pm,
                       @Fn<@Sized<@Z,n>,@Sized<@Z,n>> q,@Sized<@Z,n> z0,@Sized<@Z,n> z1)
    expects(ha : pointwise(@Z,n,lambda(@Z a,@Z b){a+b},pa),hm : pointwise(@Z,n,lambda(@Z a,@Z b){a*b},pm),
            hq : pointwise_unary(@Z,n,lambda(@Z a){@Z(0)-a},q),c0 : constant_vector(@Z,n,@Z(0),z0),
            c1 : constant_vector(@Z,n,@Z(1),z1))
    proves(ring(@Sized<@Z,n>,pa,pm,q,z0,z1))
{
    let r = client_integer_ring();
    exact pointwise_ring(@Z,n,lambda(@Z a,@Z b){a+b},lambda(@Z a,@Z b){a*b},lambda(@Z a){@Z(0)-a},@Z(0),@Z(1),pa,pm,q,z0,z1);
}
law client_vector_absorbing(@N n,@Fn<@Sized<@Z,n>,@Sized<@Z,n>,@Sized<@Z,n>> pa,@Fn<@Sized<@Z,n>,@Sized<@Z,n>,@Sized<@Z,n>> pm,
                            @Fn<@Sized<@Z,n>,@Sized<@Z,n>> q,@Sized<@Z,n> z0,@Sized<@Z,n> z1,@Sized<@Z,n> v)
    expects(ha : pointwise(@Z,n,lambda(@Z a,@Z b){a+b},pa),hm : pointwise(@Z,n,lambda(@Z a,@Z b){a*b},pm),
            hq : pointwise_unary(@Z,n,lambda(@Z a){@Z(0)-a},q),c0 : constant_vector(@Z,n,@Z(0),z0),
            c1 : constant_vector(@Z,n,@Z(1),z1))
    proves(pm(v,z0) == z0 && pm(z0,v) == z0)
{
    let r = client_vector_ring(n,pa,pm,q,z0,z1);
    exact ring_zero_absorbing((@Sized<@Z,n>),pa,pm,q,z0,v);
}
law client_reads(@Type T,@N n,@Sized<T,n> s,@Sized<T,n> t)
    expects(h : forall(@N i){i < size(s) && i < size(t) ==> s[i] == t[i]})
    proves(s == t)
{
    exact vector_equal_by_reads(T,n,s,t);
}
law client_zero(@Type T,@Sized<T,@N(0)> s,@Sized<T,@N(0)> t)
    proves(t == s)
{
    exact vector_empty_unique(T,t,s);
}
int main() { return 7; }
CPP
"$cppl" -std=c++20 -I"$root/stdlib/include" client.cpp -o client --cppl-emit-evidence=client.ev \
    --cppl-emit-projection=client.ii --cppl-trust-report > client.report
grep -Eq '^Laws trusted: +0$' client.report
"$recheck" client.ev > client.log
for name in client_vector_group client_vector_cancel client_natural_monoid client_integer_ring client_vector_ring \
            client_vector_absorbing client_reads client_zero; do
    grep -Fq "law proposition $((${#name})):$name " client.ev
done
proven=$(grep -Eo '^Laws proven: +[0-9]+' client.report | grep -Eo '[0-9]+$')
[[ $proven -gt $total ]]
grep -Fq "$proven proven assumption-free, 0 proven relative to trusted premises, 0 trusted, 0 rejected" client.log
status=0
./client || status=$?
test "$status" = 7
if grep -Eq '@def|@Type|@Sized|law |lambda' client.ii; then exit 1; fi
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

# A group of vectors owes a group of elements: a monoid is not enough.
sed 's/^    expects (s : group(T, f, e, g), h : pointwise(T, n, f, p), m : pointwise_unary(T, n, g, q),$/    expects (s : monoid(T, f, e), h : pointwise(T, n, f, p), m : pointwise_unary(T, n, g, q),/' \
    "$header" > weakened.hpp
if cmp -s "$header" weakened.hpp; then exit 1; fi
printf '#include "weakened.hpp"\n' > weakened.cpp
refuse weakened "mathematical declaration 'pointwise_group': typed Law is not proven"

# One index of associativity needs associativity of the elements, not
# commutativity.
sed 's/^    let a1 = associative_apply(T, f, u\[i\], v\[i\], w\[i\]);$/    let a1 = commutative_apply(T, f, u[i], v[i]);/' \
    "$header" > damaged.hpp
if cmp -s "$header" damaged.hpp; then exit 1; fi
printf '#include "damaged.hpp"\n' > damaged.cpp
refuse damaged "mathematical declaration 'pointwise_associative_at'"

# A specification of reads that swaps the operands is another operation.
sed 's/==> p(v, w)\[i\] == f(v\[i\], w\[i\])$/==> p(v, w)[i] == f(w[i], v[i])/' "$header" > swapped.hpp
if cmp -s "$header" swapped.hpp; then exit 1; fi
printf '#include "swapped.hpp"\n' > swapped.cpp
refuse swapped "typed Law is not proven"

# Multiplication of integers has no inverse: the element group is owed.
cat > wrong.cpp <<'CPP'
#include <cppl/vector_algebra.hpp>
law wrong(@N n,@Fn<@Sized<@Z,n>,@Sized<@Z,n>,@Sized<@Z,n>> p,@Fn<@Sized<@Z,n>,@Sized<@Z,n>> q,@Sized<@Z,n> z)
    expects(h : pointwise(@Z,n,lambda(@Z a,@Z b){a*b},p),m : pointwise_unary(@Z,n,lambda(@Z a){@Z(0)-a},q),
            c : constant_vector(@Z,n,@Z(1),z))
    proves(abelian_group(@Sized<@Z,n>,p,z,q))
{
    let g = integer_multiplicative_monoid();
    exact pointwise_abelian_group(@Z,n,lambda(@Z a,@Z b){a*b},p,@Z(1),lambda(@Z a){@Z(0)-a},q,z);
}
CPP
refuse wrong "mathematical declaration 'wrong'"

# Equal entries make equal vectors only where both are read in bounds.
cat > unread.cpp <<'CPP'
#include <cppl/vector_algebra.hpp>
law unread(@N n,@Sized<@Z,n> s,@Sized<@Z,n> t)
    expects(h : forall(@N i){branch(i < size(s),u,at(s,i,u),@Z(0)) == @Z(0)})
    proves(s==t)
{
    exact vector_extensional(@Z,n,s,t,@Z(0));
}
CPP
refuse unread 'not proven'

cat > same_side.cpp <<'CPP'
#include <cppl/vector_algebra.hpp>
law same_side(@Type T,@N n,@Sized<T,n> s,@Sized<T,n> t)
    expects(h : forall(@N i){i < size(s) && i < size(t) ==> s[i] == s[i]})
    proves(s == t)
{
    exact vector_equal_by_reads(T,n,s,t);
}
CPP
refuse same_side 'not proven'
sed '/^law vector_empty_unique/s/@N(0)/@N(1)/g' "$header" > singleton.hpp
printf '#include "singleton.hpp"\n' > singleton.cpp
refuse singleton "mathematical declaration 'vector_empty_unique': typed Law is not proven"

# Altered evidence: one lemma reference of a written body is redirected.
awk '!edited {edited=sub(/\(lemma 2 /,"(lemma 3 ")} {print}' header.ev > edited.ev
if cmp -s header.ev edited.ev; then exit 1; fi
status=0
"$recheck" edited.ev > edited.log 2>&1 || status=$?
test "$status" != 0
if grep -Fq "$total proven assumption-free" edited.log; then exit 1; fi
echo "vectors: $laws Laws, $total obligations rechecked without assumptions"
