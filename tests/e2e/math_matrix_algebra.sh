#!/usr/bin/env bash
# SPEC: SCHEMA-031 SCHEMA-067 SCHEMA-070 CXXTYPE-016
# The matrix Laws of <cppl/matrix_algebra.hpp>: a matrix @Sized<@Sized<T,m>,n>
# under pointwise operations is an abelian group, a commutative monoid or a
# ring whenever its elements are, by invoking the vector Laws of
# <cppl/vector_algebra.hpp> at the elements and again at the rows. A client
# makes integer matrices an abelian group by one call and cancels at
# matrices through the abstract group Law. Everything is proven, rechecked
# and erased.
set -euo pipefail
cppl=$1
clang=$4
recheck=$5
root=$(cd "$(dirname "$0")/../.." && pwd)
header=$root/stdlib/include/cppl/matrix_algebra.hpp
mkdir -p "$3"
cd "$(mktemp -d "$3/matrices.XXXXXXXX")"

laws=$(grep -c '^law ' "$header")
[[ $laws -ge 3 ]]

printf '#include <cppl/vector_algebra.hpp>\n' > vectors.cpp
"$cppl" -std=c++20 -fsyntax-only -I"$root/stdlib/include" vectors.cpp --cppl-trust-report > vectors.report
base=$(grep -Eo '^Laws proven: +[0-9]+' vectors.report | grep -Eo '[0-9]+$')

printf '#include <cppl/matrix_algebra.hpp>\n' > header.cpp
"$cppl" -std=c++20 -fsyntax-only -I"$root/stdlib/include" header.cpp --cppl-emit-evidence=header.ev \
    --cppl-emit-projection=header.ii --cppl-trust-report > header.report
grep -Eq '^Laws trusted: +0$' header.report
"$recheck" header.ev > header.log
total=$(grep -Eo '^Laws proven: +[0-9]+' header.report | grep -Eo '[0-9]+$')
[[ $total -gt $((base + laws)) ]]
grep -Fq "$total proven assumption-free, 0 proven relative to trusted premises, 0 trusted, 0 rejected of $total obligations," header.log
for name in matrix_abelian_group matrix_commutative_monoid matrix_ring; do
    grep -Fq "law proposition $((${#name})):$name " header.ev
done
if grep -Eq '@def|@Type|@Fn|@Prop|@Sized|law |lambda' header.ii; then exit 1; fi

cat > client.cpp <<'CPP'
#include <cppl/matrix_algebra.hpp>
law client_matrix_group(@N m, @N n, @Fn<@Sized<@Z, m>, @Sized<@Z, m>, @Sized<@Z, m>> pr, @Fn<@Sized<@Z, m>, @Sized<@Z, m>> qr,
                        @Sized<@Z, m> zr, @Fn<@Sized<@Sized<@Z, m>, n>, @Sized<@Sized<@Z, m>, n>, @Sized<@Sized<@Z, m>, n>> pm,
                        @Fn<@Sized<@Sized<@Z, m>, n>, @Sized<@Sized<@Z, m>, n>> qm, @Sized<@Sized<@Z, m>, n> zm)
    expects (hr : pointwise(@Z, m, lambda(@Z a, @Z b){a + b}, pr), mr : pointwise_unary(@Z, m, lambda(@Z a){@Z(0) - a}, qr),
            cr : constant_vector(@Z, m, @Z(0), zr), hm : pointwise((@Sized<@Z, m>), n, pr, pm),
            mm : pointwise_unary((@Sized<@Z, m>), n, qr, qm), cm : constant_vector((@Sized<@Z, m>), n, zr, zm))
    proves (abelian_group(@Sized<@Sized<@Z, m>, n>, pm, zm, qm))
{
    let g = integer_additive_group();
    exact matrix_abelian_group(@Z, m, n, lambda(@Z a, @Z b){a + b}, @Z(0), lambda(@Z a){@Z(0) - a}, pr, qr, zr, pm, qm, zm);
}
law client_matrix_cancel(@N m, @N n, @Fn<@Sized<@Z, m>, @Sized<@Z, m>, @Sized<@Z, m>> pr, @Fn<@Sized<@Z, m>, @Sized<@Z, m>> qr,
                         @Sized<@Z, m> zr, @Fn<@Sized<@Sized<@Z, m>, n>, @Sized<@Sized<@Z, m>, n>, @Sized<@Sized<@Z, m>, n>> pm,
                         @Fn<@Sized<@Sized<@Z, m>, n>, @Sized<@Sized<@Z, m>, n>> qm, @Sized<@Sized<@Z, m>, n> zm,
                         @Sized<@Sized<@Z, m>, n> a, @Sized<@Sized<@Z, m>, n> b, @Sized<@Sized<@Z, m>, n> c)
    expects (hr : pointwise(@Z, m, lambda(@Z x, @Z y){x + y}, pr), mr : pointwise_unary(@Z, m, lambda(@Z x){@Z(0) - x}, qr),
            cr : constant_vector(@Z, m, @Z(0), zr), hm : pointwise((@Sized<@Z, m>), n, pr, pm),
            mm : pointwise_unary((@Sized<@Z, m>), n, qr, qm), cm : constant_vector((@Sized<@Z, m>), n, zr, zm),
            e : pm(a, b) == pm(a, c))
    proves (b == c)
{
    let g = client_matrix_group(m, n, pr, qr, zr, pm, qm, zm);
    exact group_cancel_left((@Sized<@Sized<@Z, m>, n>), pm, zm, qm, a, b, c);
}
int main() { return 7; }
CPP
"$cppl" -std=c++20 -I"$root/stdlib/include" client.cpp -o client --cppl-emit-evidence=client.ev \
    --cppl-emit-projection=client.ii --cppl-trust-report > client.report
grep -Eq '^Laws trusted: +0$' client.report
"$recheck" client.ev > client.log
for name in client_matrix_group client_matrix_cancel; do
    grep -Fq "law proposition $((${#name})):$name " client.ev
done
proven=$(grep -Eo '^Laws proven: +[0-9]+' client.report | grep -Eo '[0-9]+$')
[[ $proven -gt $total ]]
grep -Fq "$proven proven assumption-free, 0 proven relative to trusted premises, 0 trusted, 0 rejected" client.log
status=0
./client || status=$?
test "$status" = 7
if grep -Eq '@def|@Type|@Fn|@Sized|law |lambda' client.ii; then exit 1; fi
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

# Elements that only form a commutative monoid give no matrix group.
sed 's/^    expects (s : abelian_group(T, f, e, g), hr : pointwise(T, m, f, pr), mr : pointwise_unary(T, m, g, qr),$/    expects (s : commutative_monoid(T, f, e), hr : pointwise(T, m, f, pr), mr : pointwise_unary(T, m, g, qr),/' \
    "$header" > monoid.hpp
if cmp -s "$header" monoid.hpp; then exit 1; fi
printf '#include "monoid.hpp"\n' > monoid.cpp
refuse monoid "mathematical declaration 'matrix_abelian_group': typed Law is not proven"

# The matrix operation must act on rows by the row operation, not by an
# element operation: the rows' Law is not the matrix's.
sed 's/^    exact pointwise_abelian_group((@Sized<T, m>), n, pr, pm, zr, qr, qm, zm);$/    exact pointwise_abelian_group(T, m, f, pr, e, g, qr, zr);/' \
    "$header" > rows.hpp
if cmp -s "$header" rows.hpp; then exit 1; fi
printf '#include "rows.hpp"\n' > rows.cpp
refuse rows "mathematical declaration 'matrix_abelian_group': instantiated result differs from the requested goal"

# Integer matrices under multiplication are no group: the client may not
# claim it from the additive Law.
cat > product.cpp <<'CPP'
#include <cppl/matrix_algebra.hpp>
law product(@N m, @N n, @Fn<@Sized<@Z, m>, @Sized<@Z, m>, @Sized<@Z, m>> pr, @Fn<@Sized<@Z, m>, @Sized<@Z, m>> qr,
            @Sized<@Z, m> zr, @Fn<@Sized<@Sized<@Z, m>, n>, @Sized<@Sized<@Z, m>, n>, @Sized<@Sized<@Z, m>, n>> pm,
            @Fn<@Sized<@Sized<@Z, m>, n>, @Sized<@Sized<@Z, m>, n>> qm, @Sized<@Sized<@Z, m>, n> zm)
    expects (hr : pointwise(@Z, m, lambda(@Z a, @Z b){a * b}, pr), mr : pointwise_unary(@Z, m, lambda(@Z a){@Z(0) - a}, qr),
            cr : constant_vector(@Z, m, @Z(1), zr), hm : pointwise((@Sized<@Z, m>), n, pr, pm),
            mm : pointwise_unary((@Sized<@Z, m>), n, qr, qm), cm : constant_vector((@Sized<@Z, m>), n, zr, zm))
    proves (abelian_group(@Sized<@Sized<@Z, m>, n>, pm, zm, qm))
{
    let g = integer_additive_group();
    exact matrix_abelian_group(@Z, m, n, lambda(@Z a, @Z b){a * b}, @Z(1), lambda(@Z a){@Z(0) - a}, pr, qr, zr, pm, qm, zm);
}
CPP
refuse product "mathematical declaration 'product': typed Law is not proven"

# Altered evidence: a lemma reference is redirected at the same width.
grep -Eo '\(lemma [0-9]+ ' header.ev | sort -u > lemmas
first=$(head -1 lemmas | grep -Eo '[0-9]+')
other=$(grep -Eo '[0-9]+' lemmas | awk -v n="$first" 'length($0) == length(n) && $0 != n {print; exit}')
[[ -n $other ]]
awk -v from="(lemma $first " -v to="(lemma $other " '!edited {i=index($0, from); if (i) {$0=substr($0,1,i-1) to substr($0,i+length(from)); edited=1}} {print}' \
    header.ev > edited.ev
if cmp -s header.ev edited.ev; then exit 1; fi
status=0
"$recheck" edited.ev > edited.log 2>&1 || status=$?
test "$status" != 0
grep -Fq 'typed Law dependency identity mismatch' edited.log
echo "matrices: $laws Laws, $total obligations rechecked without assumptions"
