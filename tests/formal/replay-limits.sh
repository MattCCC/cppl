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
}
leaf='(FarkasSum (L (Pair 0 1)))'
small=$leaf
for ((i=0;i<13;i++)); do small="(IntegerSplit (L) 0 $small $small)"; done
# 2^14-1 nodes: the largest odd node count no greater than the native cap.
large="(IntegerSplit (L) 0 $small (IntegerSplit (L) 0 $leaf $leaf))"
check "(CertificateCase 0 (L (Constraint (L) 1)) (L) $small)" 0 $'MATCH\n'
check "(CertificateCase 0 (L (Constraint (L) 1)) (L) $large)" 1 $'REJECTED\n'
# The exact mathematical model is still unbounded. Only replay refuses.
check "(ExactCertificateCase 0 (L (Constraint (L) 1)) (L) $large)" 0 $'MATCH\n'
chain=$leaf
for ((i=0;i<512;i++)); do chain="(IntegerSplit (L) 0 $chain $leaf)"; done
check "(CertificateCase 0 (L (Constraint (L) 1)) (L) $chain)" 0 $'MATCH\n'
check "(CertificateCase 0 (L (Constraint (L) 1)) (L) (IntegerSplit (L) 0 $chain $leaf))" 1 $'REJECTED\n'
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
z='(TInt 0 true)'; huge='(Lit 0 true 170141183460469231731687303715884105728)'
zp="(PEq $z $huge $huge)"
check "(TermCase (L) (L $z) $huge $zp (Lit 0 true 0) 0 (Some $z) None $huge $zp $huge $zp)" 1 $'REJECTED\n'
printf '%s extracted replay resource-limit assertions passed\n' "$count"
