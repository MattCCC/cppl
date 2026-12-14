#!/usr/bin/env bash
# Independent fixed arithmetic systems with explicit contradictory sums or
# satisfying assignments. This tests the extracted certificate endpoint
# directly, not just the equality of two opaque status streams.
set -euo pipefail
[[ $# == 2 ]] || exit 2
checker=$1 work=$2
mkdir -p "$work"
wire="$work/certificates.wire"; expected="$work/certificates.expected"
printf '(Batch (L\n' > "$wire"; : > "$expected"; : > "$work/certificates.origins"
count=0
add() {
    local name=$1 verdict=$2 variables=$3 constraints=$4 disjunctions=$5 proof=$6
    printf '(%s %s %s %s %s)\n' "${7:-CertificateCase}" "$variables" "$constraints" "$disjunctions" "$proof" >> "$wire"
    printf '%s\n' "${verdict/PROVEN/MATCH}" >> "$expected"
    printf '%s\n' "$name" >> "$work/certificates.origins"
    count=$((count+1))
}
empty='(L)'; bad='(FarkasSum (L))'; f0='(FarkasSum (L (Pair 0 1)))'; f1='(FarkasSum (L (Pair 1 1)))'
for a in 1 2 3 7 31 127 65535 2147483647 4294967296 9223372036854775807; do
    # x <= 0 and -x + a <= 0. Adding the two cancels x with +a.
    cs="(L (Constraint (L (Pair 0 1)) 0) (Constraint (L (Pair 0 -1)) $a))"
    sat='(L (Constraint (L (Pair 0 1)) 0) (Constraint (L (Pair 0 -1)) 0))'
    for m in 1 2 3 17 65537 9223372036854775807; do
        sum="(FarkasSum (L (Pair 0 $m) (Pair 1 $m)))"
        add "farkas-$a-$m" PROVEN 1 "$cs" "$empty" "$sum"
        add "satisfiable-$a-$m" REJECTED 1 "$sat" "$empty" "$sum"
        add "negative-$a-$m" REJECTED 1 "$cs" "$empty" "(FarkasSum (L (Pair 0 -$m) (Pair 1 $m)))"
        add "zero-$a-$m" REJECTED 1 "$cs" "$empty" "(FarkasSum (L (Pair 0 0) (Pair 1 $m)))"
        add "duplicate-$a-$m" REJECTED 1 "$cs" "$empty" "(FarkasSum (L (Pair 0 $m) (Pair 0 $m)))"
        add "order-$a-$m" REJECTED 1 "$cs" "$empty" "(FarkasSum (L (Pair 1 $m) (Pair 0 $m)))"
        add "index-$a-$m" REJECTED 1 "$cs" "$empty" "(FarkasSum (L (Pair 0 $m) (Pair 2 $m)))"
        add "uncancelled-$a-$m" REJECTED 1 "$cs" "$empty" "(FarkasSum (L (Pair 0 $m)))"
    done
done
# Integer split genuinely necessary: 2*x=1 has a rational solution, but no
# integer solution. x<=0 contradicts -2*x+1<=0; x>=1 contradicts 2*x-1<=0.
for shift in -31 -7 -1 0 1 7 31; do
    cs="(L (Constraint (L (Pair 0 2)) $((-2*shift-1))) (Constraint (L (Pair 0 -2)) $((2*shift+1))))"
    low='(FarkasSum (L (Pair 1 1) (Pair 2 2)))'; high='(FarkasSum (L (Pair 0 1) (Pair 2 2)))'
    split="(IntegerSplit (L (Pair 0 1)) $((-shift)) $low $high)"
    add "split-$shift" PROVEN 1 "$cs" "$empty" "$split"
    add "split-left-$shift" REJECTED 1 "$cs" "$empty" "(IntegerSplit (L (Pair 0 1)) $((-shift)) $bad $high)"
    add "split-right-$shift" REJECTED 1 "$cs" "$empty" "(IntegerSplit (L (Pair 0 1)) $((-shift)) $low $bad)"
    add "split-swapped-$shift" REJECTED 1 "$cs" "$empty" "(IntegerSplit (L (Pair 0 1)) $((-shift)) $high $low)"
    add "split-index-$shift" REJECTED 1 "$cs" "$empty" "(IntegerSplit (L (Pair 1 1)) $((-shift)) $low $high)"
    add "split-zero-$shift" REJECTED 1 "$cs" "$empty" "(IntegerSplit (L (Pair 0 0)) $((-shift)) $low $high)"
    add "split-dupe-$shift" REJECTED 1 "$cs" "$empty" "(IntegerSplit (L (Pair 0 1) (Pair 0 1)) $((-shift)) $low $high)"
    add "split-offset-$shift" REJECTED 1 "$cs" "$empty" "(IntegerSplit (L (Pair 0 1)) $((1-shift)) $low $high)"
done
# Disjunction has two independently impossible branches, and a negative case
# where either branch is made satisfiable.
for a in 1 2 7 31 65535; do
    for b in 1 3 17 127 65537; do
        ds="(L (Pair (Constraint (L) $a) (Constraint (L) $b)))"
        dleft="(L (Pair (Constraint (L) 0) (Constraint (L) $b)))"
        dright="(L (Pair (Constraint (L) $a) (Constraint (L) 0)))"
        cases="(DisjunctionCases 0 $f0 $f0)"
        add "cases-$a-$b" PROVEN 0 "$empty" "$ds" "$cases"
        add "cases-left-$a-$b" REJECTED 0 "$empty" "$dleft" "$cases"
        add "cases-right-$a-$b" REJECTED 0 "$empty" "$dright" "$cases"
        add "cases-index-$a-$b" REJECTED 0 "$empty" "$ds" "(DisjunctionCases 1 $f0 $f0)"
        add "cases-proof-left-$a-$b" REJECTED 0 "$empty" "$ds" "(DisjunctionCases 0 $bad $f0)"
        add "cases-proof-right-$a-$b" REJECTED 0 "$empty" "$ds" "(DisjunctionCases 0 $f0 $bad)"
    done
done
# Keep the exact model test and require the native-width replay to refuse
# the same product. Neither test endpoint may accept a public document.
max=170141183460469231731687303715884105727
add wide-positive PROVEN 0 "(L (Constraint (L) $max))" "$empty" "(FarkasSum (L (Pair 0 $max)))" ExactCertificateCase
add wide-negative REJECTED 0 "(L (Constraint (L) -$max))" "$empty" "(FarkasSum (L (Pair 0 $max)))" ExactCertificateCase
add max-ok PROVEN 0 "(L (Constraint (L) $max))" "$empty" "$f0"
add product-overflow REJECTED 0 "(L (Constraint (L) $max))" "$empty" "(FarkasSum (L (Pair 0 $max)))"
# The scaled constant overflows, but its sum with -1 is representable.
add product-cancel REJECTED 0 "(L (Constraint (L) -1) (Constraint (L) 85070591730234615865843651857942052864))" \
    "$empty" "(FarkasSum (L (Pair 0 1) (Pair 1 2)))"
add sum-overflow REJECTED 0 "(L (Constraint (L) $max) (Constraint (L) 1) (Constraint (L) -1))" "$empty" \
    "(FarkasSum (L (Pair 0 1) (Pair 1 1) (Pair 2 1)))"
add empty REJECTED 0 "$empty" "$empty" "$bad"
add absent REJECTED 0 "$empty" "$empty" "$f1"
printf '))\n' >> "$wire"
status=0; "$checker" --test-cases "$wire" > "$work/certificates.actual" || status=$?
[[ $status == 1 ]]; diff -u "$expected" "$work/certificates.actual"
# Keep the independent mathematical resource-policy tests as well as the
# certificate runner that ELin actually uses. No second public checker.
sed 's/(CertificateCase /(PolicyCertificateCase /g' "$wire" > "$work/policy-certificates.wire"
status=0; "$checker" --test-cases "$work/policy-certificates.wire" > "$work/policy-certificates.actual" || status=$?
[[ $status == 1 ]]; diff -u "$expected" "$work/policy-certificates.actual"
[[ $count == 694 ]]; printf '%s\n' "$count known-answer certificate cases passed for each endpoint"
