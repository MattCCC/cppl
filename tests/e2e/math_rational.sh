#!/usr/bin/env bash
# SPEC: SCHEMA-084 SCHEMA-086 SCHEMA-087 SCHEMA-088 SCHEMA-096
# The rational numbers of <cppl/rational.hpp>, a quotient of fractions: the
# relation, sum, product, negation and order respect the representative, the
# integers embed, and the Laws state a dense Archimedean ordered field. Every
# Law is proven without assumptions, rechecked and erased. A client computes
# with fractions, cites the Laws and keeps a C++ type of the same name. A
# representative observed, a factor or divisor that may be zero, a false
# equation and a damaged definition or statement are refused.
set -euo pipefail
cppl=$1
clang=$4
recheck=$5
root=$(cd "$(dirname "$0")/../.." && pwd)
header=$root/stdlib/include/cppl/rational.hpp
fixtures=$2/negative/math_rational
mkdir -p "$3"
cd "$(mktemp -d "$3/rational.XXXXXXXX")"

laws=$(grep -c '^law ' "$header")
[[ $laws -ge 68 ]]

# The bodies of the Laws, the claims of the quotient and those of its lifts are
# obligations of their own, so there are more of them than Laws.
proven_in() {
    grep -Eo '^Laws proven: +[0-9]+' "$1" | grep -Eo '[0-9]+$'
}
printf '#include <cppl/rational.hpp>\n' > header.cpp
"$cppl" -std=c++20 -fsyntax-only -I"$root/stdlib/include" header.cpp --cppl-emit-evidence=header.ev \
    --cppl-emit-projection=header.ii --cppl-trust-report > header.report
grep -Eq '^Laws trusted: +0$' header.report
proven=$(proven_in header.report)
[[ $proven -gt $((laws + 7)) ]]
"$recheck" header.ev > header.log
grep -Fq "$proven proven assumption-free, 0 proven relative to trusted premises, 0 trusted, 0 rejected of $proven obligations," header.log
for name in RationalReflexive RationalSymmetric RationalTransitive rational_sumIndependent \
            rational_productIndependent rational_negativeIndependent rational_lessIndependent \
            rational_as_fraction rational_fraction_value rational_fraction_equal rational_fraction_less \
            rational_embeds_equal rational_embeds_less rational_embeds_sum rational_embeds_product \
            rational_embeds_negative rational_sum_commutative rational_sum_associative rational_sum_zero \
            rational_sum_negative rational_product_commutative rational_product_associative \
            rational_product_one rational_product_zero rational_product_negative \
            rational_product_distributive rational_zero_product rational_product_cancel \
            rational_division_exists rational_less_irreflexive rational_less_asymmetric rational_less_total \
            rational_less_transitive rational_negative_less rational_sum_less rational_product_less \
            rational_dense rational_archimedean; do
    grep -Fq "law proposition $((${#name})):$name " header.ev
done
# A line marker names the header; every other line of it is gone.
if grep -v '^#' header.ii | { grep -Eq '@|law |ratio|Rational' && cat > /dev/null; }; then exit 1; fi

# Clients compute with fractions, chain the order, divide by three and cancel
# it. `struct Rational` is C++ and does not meet the quotient's name.
cat > client.cpp <<'CPP'
#include <cppl/rational.hpp>
law client_halves()
    proves (rational_sum(rational_fraction(@Z(1), @N(1)), rational_fraction(@Z(1), @N(1))) == rational(@Z(1)));
law client_reduced()
    proves (rational_fraction(@Z(2), @N(5)) == rational_fraction(@Z(1), @N(2)));
law client_between(Rational a, Rational b, Rational c, Rational d)
    expects (g : rational_less(a, b), h : rational_less(b, c), k : rational_less(c, d))
    proves (rational_less(a, d))
{
    let l : rational_less(a, c) = rational_less_transitive(a, b, c);
    exact rational_less_transitive(a, c, d);
}
law client_third(Rational a)
    proves (exists(@Z m){exists(@N c){rational_product(rational(@Z(3)), rational_fraction(m, c)) == a}})
{
    exact rational_division_exists(a, rational(@Z(3)));
}
law client_only_third(Rational a, Rational b)
    expects (h : rational_product(a, rational(@Z(3))) == rational_product(b, rational(@Z(3))))
    proves (a == b)
{
    exact rational_product_cancel(a, b, rational(@Z(3)));
}
struct Rational {
    int numerator;
};
int main() {
    return Rational{7}.numerator;
}
CPP
"$cppl" -std=c++20 -I"$root/stdlib/include" client.cpp -o client --cppl-emit-evidence=client.ev \
    --cppl-emit-projection=client.ii --cppl-trust-report > client.report
grep -Eq '^Laws trusted: +0$' client.report
"$recheck" client.ev > client.log
for name in client_halves client_reduced client_between client_third client_only_third; do
    grep -Fq "law proposition $((${#name})):$name " client.ev
done
grep -Fq "$(proven_in client.report) proven assumption-free, 0 proven relative to trusted premises, 0 trusted, 0 rejected" client.log
[[ $(proven_in client.report) -gt $((proven + 5)) ]]
status=0
./client || status=$?
test "$status" = 7
if grep -v '^#' client.ii | { grep -Eq '@|law |ratio' && cat > /dev/null; }; then exit 1; fi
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

# A representative is not a property of the rational it stands for.
cat > observed.cpp <<'CPP'
#include <cppl/rational.hpp>
law observed(Rational a) proves (fst(a) == fst(a));
CPP
refuse observed "a value of a quotient is observed only by its lifts and by equality (SCHEMA-086)"
# Cancelling a factor and dividing owe that it is not zero, scaling the order
# that it is positive; zero refutes each.
cat > uncancelled.cpp <<'CPP'
#include <cppl/rational.hpp>
law uncancelled(Rational a, Rational b, Rational c)
    expects (h : rational_product(a, c) == rational_product(b, c))
    proves (a == b)
{
    exact rational_product_cancel(a, b, c);
}
CPP
cat > divided.cpp <<'CPP'
#include <cppl/rational.hpp>
law divided(Rational a)
    proves (exists(@Z m){exists(@N c){rational_product(rational(@Z(0)), rational_fraction(m, c)) == a}})
{
    exact rational_division_exists(a, rational(@Z(0)));
}
CPP
cat > scaled.cpp <<'CPP'
#include <cppl/rational.hpp>
law scaled(Rational a, Rational b, Rational c)
    expects (h : rational_less(a, b))
    proves (rational_less(rational_product(a, c), rational_product(b, c)))
{
    exact rational_product_less(a, b, c);
}
CPP
for name in uncancelled divided scaled; do
    refuse "$name" "law '$name' is not proven"
    grep -Fq "counterexample: the goal is false" "$name.err"
done
# One half is not one third, and no integer lies between two that follow each
# other, dense as the rationals are.
cat > halves.cpp <<'CPP'
#include <cppl/rational.hpp>
law halves() proves (rational_fraction(@Z(1), @N(1)) == rational_fraction(@Z(1), @N(2)));
CPP
refuse halves "law 'halves' is not proven"
cat > between.cpp <<'CPP'
#include <cppl/rational.hpp>
law between(@Z m, @Z n)
    expects (h : rational_less(rational(m), rational(n)))
    proves (rational_less(rational(m), rational(n - @Z(1))));
CPP
refuse between "law 'between' is not proven"
cat > reversed.cpp <<'CPP'
#include <cppl/rational.hpp>
law reversed(Rational a, Rational b, Rational c)
    expects (g : rational_less(a, b), h : rational_less(b, c))
    proves (rational_less(a, c))
{
    exact rational_less_transitive(c, b, a);
}
CPP
refuse reversed "mathematical declaration 'reversed': instantiated result differs from the requested goal"

# Damaged definitions: a denominator that may be zero, and a sum of numerators
# over the product of the denominators, which depends on the representative.
# Damaged statements: a total order without equality, negation keeping the
# order, a multiple of any rational but zero above every other, and an integer
# as the sum of its neighbours. Each damaged header is written out in
# fixtures/negative/math_rational beside the unit that includes it; it is the
# header with the one line `from` replaced by `to`, and stays so.
damaged() {
    local name=$1 law=$2 from=$3 to=$4
    if [[ $(diff "$header" "$fixtures/$name.hpp" | grep '^[<>]') != "< $from"$'\n'"> $to" ]]; then
        echo "$fixtures/$name.hpp is not $header with the one line replaced" >&2
        exit 1
    fi
    cp "$fixtures/$name.hpp" "$fixtures/$name.cpp" .
    refuse "$name" "law '$law' is not proven"
}
damaged denominator ratio_denominator_positive \
    '@def ratio_denominator(@Sigma(@Z n){@N} x) : @Z = toInt(snd(x) + @N(1));' \
    '@def ratio_denominator(@Sigma(@Z n){@N} x) : @Z = toInt(snd(x));'
damaged numerators ratio_sum_left \
    '          pair(fst(x) * ratio_denominator(y) + fst(y) * ratio_denominator(x), snd(x) * snd(y) + snd(x) + snd(y));' \
    '          pair(fst(x) + fst(y), snd(x) * snd(y) + snd(x) + snd(y));'
damaged total rational_less_total '    proves (rational_less(a, b) || a == b || rational_less(b, a));' \
    '    proves (rational_less(a, b) || rational_less(b, a));'
damaged negated rational_negative_less \
    '    proves (rational_less(rational_negative(a), rational_negative(b)) <==> rational_less(b, a));' \
    '    proves (rational_less(rational_negative(a), rational_negative(b)) <==> rational_less(a, b));'
damaged multiple rational_archimedean '    expects (h : rational_less(rational(@Z(0)), a))' \
    '    expects (h : !(a == rational(@Z(0))))'
damaged embedded rational_embeds_sum '    proves (rational_sum(rational(m), rational(n)) == rational(m + n));' \
    '    proves (rational_sum(rational(m), rational(n)) == rational(m + n + @Z(1)));'
echo "rationals: $laws Laws, $proven obligations rechecked without assumptions"
