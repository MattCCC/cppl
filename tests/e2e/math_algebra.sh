#!/usr/bin/env bash
# SPEC: SCHEMA-001 SCHEMA-006 SCHEMA-066 SCHEMA-067 SCHEMA-070 SCHEMA-074
# The abstract algebra of <cppl/algebra.hpp>: every structure Law is proven
# once over arbitrary operations, rechecked without assumptions, erased, and
# applied at concrete carriers by ordinary invocation in a client unit.
set -euo pipefail
cppl=$1
clang=$4
recheck=$5
root=$(cd "$(dirname "$0")/../.." && pwd)
header=$root/stdlib/include/cppl/algebra.hpp
mkdir -p "$3"
cd "$(mktemp -d "$3/algebra.XXXXXXXX")"

laws=$(grep -c '^law ' "$header")
[[ $laws -ge 67 ]]

# The header alone: every Law and each claim of its written bodies.
printf '#include <cppl/algebra.hpp>\n' > header.cpp
"$cppl" -std=c++20 -fsyntax-only -I"$root/stdlib/include" header.cpp --cppl-emit-evidence=header.ev \
    --cppl-emit-projection=header.ii --cppl-trust-report > header.report
grep -Eq '^Laws trusted: +0$' header.report
"$recheck" header.ev > header.log
total=$(grep -Eo '^Laws proven: +[0-9]+' header.report | grep -Eo '[0-9]+$')
grep -Fq "$total proven assumption-free, 0 proven relative to trusted premises, 0 trusted, 0 rejected of $total obligations," header.log
for name in group_cancel_left group_inverse_product ring_negate_both lattice_order boolean_complement_unique \
            total_order_flip integer_additive_group natural_total_order order_lattice join_associative \
            meet_greatest_identity order_bounded_lattice order_join_monoid field_ring field_cancel field_zero_divisor \
            field_inverse_involutive field_inverse_product ordered_square_nonnegative ordered_one_nonnegative \
            integer_ordered_ring ordered_add_nonnegative ordered_negate_reverses ordered_multiply_nonnegative; do
    grep -Fq "law proposition $((${#name})):$name " header.ev
done
if grep -Eq '@def|@Type|@Fn|@Prop|law |lambda' header.ii; then exit 1; fi

# A client applies the same abstract Laws at integers and naturals.
cat > client.cpp <<'CPP'
#include <cppl/algebra.hpp>
law integer_cancel(@Z a,@Z b,@Z c) expects(a+b==a+c) proves(b==c)
{ exact group_cancel_left(@Z,lambda(@Z x,@Z y){x+y},@Z(0),lambda(@Z x){@Z(0)-x},a,b,c); }
law integer_negate_sum(@Z a,@Z b) proves(@Z(0)-(a+b)==(@Z(0)-b)+(@Z(0)-a))
{ exact group_inverse_product(@Z,lambda(@Z x,@Z y){x+y},@Z(0),lambda(@Z x){@Z(0)-x},a,b); }
law integer_product_swap(@Z a,@Z b,@Z c,@Z d) proves((a*b)*(c*d)==(a*c)*(b*d))
{ exact commutative_monoid_swap(@Z,lambda(@Z x,@Z y){x*y},@Z(1),a,b,c,d); }
law integer_negate_product(@Z a,@Z b) proves((@Z(0)-a)*b==@Z(0)-a*b)
{ exact ring_negate_left(@Z,lambda(@Z x,@Z y){x+y},lambda(@Z x,@Z y){x*y},lambda(@Z x){@Z(0)-x},@Z(0),a,b); }
law natural_flip(@N a,@N b) proves(!(a<=b) ==> b<=a)
{ exact total_order_flip(@N,lambda(@N x,@N y){x<=y},a,b); }
int main() { return 7; }
CPP
"$cppl" -std=c++20 -I"$root/stdlib/include" client.cpp -o client --cppl-emit-evidence=client.ev \
    --cppl-emit-projection=client.ii --cppl-trust-report > client.report
grep -Eq '^Laws trusted: +0$' client.report
"$recheck" client.ev > client.log
grep -Fq "$((total + 5)) proven assumption-free, 0 proven relative to trusted premises, 0 trusted, 0 rejected" client.log
status=0
./client || status=$?
test "$status" = 7
if grep -Eq '@def|@Type|law |lambda' client.ii; then exit 1; fi
"$clang" -std=c++20 -x c++-cpp-output client.ii -o native
status=0
./native || status=$?
test "$status" = 7

# A typed client takes the ordered ring Laws at the integers from the proven
# instance Laws, and a field Law at any field.
cat > ordered.cpp <<'CPP'
#include <cppl/algebra.hpp>
law entry_square(@Seq<@Z> s, @N i) expects(h : i < size(s)) proves(@Z(0) <= s[i] * s[i])
{
    let g = integer_additive_group();
    let d = integer_distributive();
    let t = integer_total_order();
    let o = integer_monotone_addition();
    let p = integer_nonnegative_product();
    exact ordered_square_nonnegative(@Z,lambda(@Z x,@Z y){x+y},lambda(@Z x,@Z y){x*y},lambda(@Z x){@Z(0)-x},@Z(0),
                                     lambda(@Z x,@Z y){x<=y},s[i]);
}
law entry_scale(@Seq<@Z> s, @N i, @N j, @Z c)
    expects(h : i < size(s), u : j < size(s), w : s[i] <= s[j], k : @Z(0) <= c)
    proves(s[i] * c <= s[j] * c)
{
    let g = integer_additive_group();
    let d = integer_distributive();
    let o = integer_monotone_addition();
    let p = integer_nonnegative_product();
    exact ordered_multiply_nonnegative(@Z,lambda(@Z x,@Z y){x+y},lambda(@Z x,@Z y){x*y},lambda(@Z x){@Z(0)-x},@Z(0),
                                       lambda(@Z x,@Z y){x<=y},s[i],s[j],c);
}
law field_square_inverse(@Type T,@Fn<T,T,T> add,@Fn<T,T,T> mul,@Fn<T,T> neg,@Fn<T,T> inv,T zero,T one,T a)
    expects(g : group(T,add,zero,neg),d : distributive(T,mul,add),m : monoid(T,mul,one),k : commutative(T,mul),
            v : nonzero_inverse(T,mul,inv,zero,one),a0 : !(a == zero))
    proves(inv(mul(a,a)) == mul(inv(a),inv(a)))
{ exact field_inverse_product(T,add,mul,neg,inv,zero,one,a,a); }
CPP
"$cppl" -std=c++20 -fsyntax-only -I"$root/stdlib/include" ordered.cpp --cppl-emit-evidence=ordered.ev \
    --cppl-trust-report > ordered.report
grep -Eq '^Laws trusted: +0$' ordered.report
ordered=$(grep -Eo '^Laws proven: +[0-9]+' ordered.report | grep -Eo '[0-9]+$')
[[ $ordered -gt $total ]]
"$recheck" ordered.ev > ordered.log
grep -Fq "$ordered proven assumption-free, 0 proven relative to trusted premises, 0 trusted, 0 rejected of $ordered obligations," ordered.log
for name in entry_square entry_scale field_square_inverse; do
    grep -Fq "law proposition $((${#name})):$name " ordered.ev
done

refuse() {
    local name=$1 reason=$2
    if "$cppl" -std=c++20 -fsyntax-only -I"$root/stdlib/include" "$name.cpp" --cppl-emit-evidence="$name.ev" \
        > "$name.out" 2> "$name.err"; then
        exit 1
    fi
    grep -Fq "$reason" "$name.err"
    test ! -s "$name.ev"
}

# A damaged statement or a weakened structure is refused, never assumed.
sed '/^law group_cancel_left(/,/^{$/ s/^    proves (b == c)$/    proves (b == a)/' "$header" > damaged.hpp
if cmp -s "$header" damaged.hpp; then exit 1; fi
printf '#include "damaged.hpp"\n' > damaged.cpp
refuse damaged "mathematical declaration 'group_cancel_left': typed Law is not proven"
sed 's/^@def monoid(@Type T, @Fn<T, T, T> f, T e) : @Prop = semigroup(T, f) && identity(T, f, e);$/@def monoid(@Type T, @Fn<T, T, T> f, T e) : @Prop = identity(T, f, e);/' \
    "$header" > weakened.hpp
if cmp -s "$header" weakened.hpp; then exit 1; fi
printf '#include "weakened.hpp"\n' > weakened.cpp
refuse weakened 'typed Law is not proven'

# Multiplication with the identity map is not a group on the integers: the
# premise of the abstract Law is owed at these arguments and fails.
cat > wrong.cpp <<'CPP'
#include <cppl/algebra.hpp>
law wrong(@Z a,@Z b,@Z c) expects(a*b==a*c) proves(b==c)
{ exact group_cancel_left(@Z,lambda(@Z x,@Z y){x*y},@Z(1),lambda(@Z x){x},a,b,c); }
CPP
refuse wrong "law 'wrong' is not proven"

# The integers are no field: no inverse operation inverts every nonzero
# integer, so the identity map is refused as one.
cat > integers.cpp <<'CPP'
#include <cppl/algebra.hpp>
law integer_inverse() proves(nonzero_inverse(@Z,lambda(@Z x,@Z y){x*y},lambda(@Z x){x},@Z(0),@Z(1)));
CPP
refuse integers "law 'integer_inverse' is not proven"

# Cancellation in a field needs a nonzero factor: without it the Law is
# refused, never assumed.
sed '/^law field_cancel(/,/^{$/ s/a0 : !(a == zero), h : mul(a, b) == mul(a, c))$/h : mul(a, b) == mul(a, c))/' \
    "$header" > cancel.hpp
if cmp -s "$header" cancel.hpp; then exit 1; fi
printf '#include "cancel.hpp"\n' > cancel.cpp
refuse cancel "mathematical declaration 'field_cancel': typed Law is not proven"

# Altered evidence: one lemma reference of a written body is redirected.
awk '!edited {edited=sub(/\(lemma 2 /,"(lemma 3 ")} {print}' header.ev > edited.ev
if cmp -s header.ev edited.ev; then exit 1; fi
status=0
"$recheck" edited.ev > edited.log 2>&1 || status=$?
test "$status" != 0
if grep -Fq "$total proven assumption-free" edited.log; then exit 1; fi
echo "algebra: $laws Laws, $total obligations rechecked without assumptions"
