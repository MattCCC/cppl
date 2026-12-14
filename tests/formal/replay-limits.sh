#!/usr/bin/env bash
# M5 resource refusal tests at the actual extracted executable boundary.
set -euo pipefail
[[ $# == 3 ]] || exit 2
root=$1 checker=$2 work=$3
mkdir -p "$work"
kernel=$(sed -n 's/.*kKernelVersion = "\([^"]*\)".*/\1/p' "$root/kernel/include/cppl/kernel/version.hpp")
core=$(sed -n 's/.*kFormalCoreVersion = "\([^"]*\)".*/\1/p' "$root/kernel/include/cppl/kernel/version.hpp")
hex() { printf 'x'; printf '%s' "$1" | od -An -v -tx1 | tr -d ' \n'; }
k=$(hex "$kernel"); c=$(hex "$core")
count=0
check() {
    local value=$1 expected=$2 output=$3 status=0
    printf '%s\n' "$value" > "$work/case.wire"
    "$checker" --test-cases "$work/case.wire" > "$work/case.actual" 2> "$work/case.err" || status=$?
    printf '%s' "$output" > "$work/case.expected"
    if [[ $status != "$expected" ]] || ! cmp -s "$work/case.expected" "$work/case.actual"; then
        echo "M5 resource case $count expected $expected, got $status" >&2
        cat "$work/case.actual" "$work/case.err" >&2; exit 1
    fi
    count=$((count+1))
    if [[ $value == '(CertificateCase '* ]]; then
        check "${value/CertificateCase/PolicyCertificateCase}" "$expected" "$output"
    fi
}
leaf='(FarkasSum (L (Pair 0 1)))'
small=$leaf
for ((i=0;i<13;i++)); do small="(IntegerSplit (L) 0 $small $small)"; done
# 2^14-1 nodes: the largest odd node count no greater than the native cap.
large="(IntegerSplit (L) 0 $small $leaf)"
check "(CertificateCase 0 (L (Constraint (L) 1)) (L) $small)" 0 $'MATCH\n'
check "(CertificateCase 0 (L (Constraint (L) 1)) (L) $large)" 1 $'REJECTED\n'
# The exact mathematical model is still unbounded. Only replay refuses.
check "(ExactCertificateCase 0 (L (Constraint (L) 1)) (L) $large)" 0 $'MATCH\n'
chain=$leaf
for ((i=0;i<512;i++)); do chain="(IntegerSplit (L) 0 $chain $leaf)"; done
check "(CertificateCase 0 (L (Constraint (L) 1)) (L) $chain)" 0 $'MATCH\n'
check "(CertificateCase 0 (L (Constraint (L) 1)) (L) (IntegerSplit (L) 0 $chain $leaf))" 1 $'REJECTED\n'
# IntegerSplit stores signed 64-bit coefficients and a signed 64-bit constant,
# even though the arithmetic system and Farkas multipliers are 128-bit.
for split in 9223372036854775807 -9223372036854775808; do
    check "(CertificateCase 1 (L (Constraint (L) 1)) (L) (IntegerSplit (L (Pair 0 $split)) $split $leaf $leaf))" 0 $'MATCH\n'
done
for split in 9223372036854775808 -9223372036854775809; do
    for form in "(IntegerSplit (L) $split $leaf $leaf)" \
                "(IntegerSplit (L (Pair 0 $split)) 0 $leaf $leaf)"; do
        check "(CertificateCase 1 (L (Constraint (L) 1)) (L) $form)" 1 $'REJECTED\n'
        check "(ExactCertificateCase 1 (L (Constraint (L) 1)) (L) $form)" 0 $'MATCH\n'
    done
done
# In one row, a variable can appear more than once in the mathematical
# representation. The intermediate sum max+1 is not a native Wide, even
# though the final coefficient is zero. The exact model still refutes it.
max=170141183460469231731687303715884105727
min=-170141183460469231731687303715884105728
for row in "(L (Pair 0 $max) (Pair 0 1) (Pair 0 -$max) (Pair 0 -1))" \
           "(L (Pair 0 $min) (Pair 0 -1) (Pair 0 $max) (Pair 0 2))"; do
    check "(CertificateCase 1 (L (Constraint $row 1)) (L) $leaf)" 1 $'REJECTED\n'
    check "(ExactCertificateCase 1 (L (Constraint $row 1)) (L) $leaf)" 0 $'MATCH\n'
done
# The order below stays within signed Wide at every addition.
check "(CertificateCase 1 (L (Constraint (L (Pair 0 $max) (Pair 0 -$max) (Pair 0 1) (Pair 0 -1)) 1)) (L) $leaf)" 0 $'MATCH\n'
# An already contradictory hypothesis gives a valid certificate; repeated
# valid facts exercise the resource gate independently of arithmetic validity.
p='(PEq (TInt 32 false) (Lit 32 false 1) (Lit 32 false 2))'
facts=''
for ((i=0;i<256;i++)); do facts+=" (Pair $p (EHyp 0))"; done
make_doc() { printf '(ReplayDocument %s %s (L) (L (ReplayObligation x (L) (PImp %s PFalse) (Some (EImpI %s (ELin (L%s) (FarkasSum (L (Pair 1 1)))))))))' "$k" "$c" "$p" "$p" "$1"; }
check "$(make_doc "$facts")" 0 $'PROVEN 0\nCOMPLETE 1\n'
check "$(make_doc "$facts (Pair $p (EHyp 0))")" 1 $'REJECTED 0\nCOMPLETE 1\n'
# Verify that a normalization refusal cannot conceal mismatched type, shift
# or instantiation. The first term is a valid fully checked comparison.
t='(TInt 8 false)'; v='(Var 0)'; shifted='(Var 1)'; a='(Lit 8 false 7)'
p="(PEq $t $v $v)"; ip="(PEq $t $a $a)"; sp="(PEq $t $shifted $shifted)"
check "(TermCase (L) (L $t) $v $p $a 0 (Some $t) (Some $v) $a $ip $shifted $sp)" 0 $'MATCH\n'
check "(TermCase (L) (L $t) $v $p $a 0 (Some $t) None $a $ip $v $sp)" 1 $'REJECTED\n'
# A variable outside its binder context is not typable, but substitution and
# normalization still have defined structural results. Both typing refusals
# must agree; the absent type is not a wildcard for any other result.
check "(TermCase (L) (L) $v $p $a 0 None (Some $v) $a $ip $shifted $sp)" 0 $'MATCH\n'
check "(TermCase (L) (L) $v $p $a 0 (Some $t) (Some $v) $a $ip $shifted $sp)" 1 $'REJECTED\n'
check "(TermCase (L) (L) $v $p $a 0 None (Some $v) $v $ip $shifted $sp)" 1 $'REJECTED\n'
z='(TInt 0 true)'; huge='(Lit 0 true 170141183460469231731687303715884105728)'
zp="(PEq $z $huge $huge)"
check "(TermCase (L) (L $z) $huge $zp (Lit 0 true 0) 0 (Some $z) None $huge $zp $huge $zp)" 1 $'REJECTED\n'
# Exercise policy guards independently of later execution guards so that a
# mutant in either layer is observable, not hidden by a second refusal.
t='(Lit 1 false 1)'; p='PFalse'; e='ERefl'
for ((i=1;i<=513;++i)); do
    t="(Prim ONot 1 false (L $t))"
    p="(PAll (TInt 8 false) $p)"
    e="(EAllI (TInt 8 false) $e)"
    if (( i >= 511 )); then
        wanted=true; if (( i > 512 )); then wanted=false; fi
        check "(TermBudgetCase $t $wanted)" 0 $'MATCH\n'
        check "(PropBudgetCase $p $wanted)" 0 $'MATCH\n'
        check "(ProofBudgetCase $e $wanted)" 0 $'MATCH\n'
    fi
done
# Exercise the extraction-only guard even when the represented execution
# independently refuses the same input.
for mode in literal coefficient; do
    check "(MagnitudeCase $mode 170141183460469231731687303715884105727 false)" 0 $'MATCH\n'
    check "(MagnitudeCase $mode 170141183460469231731687303715884105728 true)" 0 $'MATCH\n'
    check "(MagnitudeCase $mode -170141183460469231731687303715884105728 true)" 0 $'MATCH\n'
done
printf '%s extracted replay resource-limit assertions passed\n' "$count"
