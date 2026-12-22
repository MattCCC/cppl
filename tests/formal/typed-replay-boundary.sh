#!/usr/bin/env bash
# SPEC: SCHEMA-007 SCHEMA-076
# SCHEMA-007. The extracted checker rebuilds a `bool` split from the Law's
# source (case_split_check in TypedLawReplay.v): the same valid structural
# proof is refused once the declaration no longer states the proven cases.
set -euo pipefail
[[ $# == 3 ]] || exit 2
root=$1 checker=$2 work=$3
mkdir -p "$work"
kernel=$(sed -n 's/.*kKernelVersion = "\([^"]*\)".*/\1/p' "$root/kernel/include/cppl/kernel/version.hpp")
core=$(sed -n 's/.*kFormalCoreVersion = "\([^"]*\)".*/\1/p' "$root/kernel/include/cppl/kernel/version.hpp")
hex() { printf 'x'; printf '%s' "$1" | od -An -v -tx1 | tr -d ' \n'; }
k=$(hex "$kernel") c=$(hex "$core")
count=0
check() {
    local value=$1 expected_status=$2 expected=$3 status=0
    printf '%s\n' "$value" > "$work/case.wire"
    "$checker" "$work/case.wire" > "$work/case.actual" 2> "$work/case.err" || status=$?
    printf '%s' "$expected" > "$work/case.expected"
    if [[ $status != "$expected_status" ]] || ! cmp -s "$work/case.expected" "$work/case.actual"; then
        echo "case $count expected $expected_status, got $status: $value" >&2
        cat "$work/case.actual" "$work/case.err" >&2
        exit 1
    fi
    count=$((count + 1))
}
token="(TValue $(hex cppl:typed-law-atom) (L))"
a1="(PEq $token (Var 1) (Var 0))" a2="(PEq $token (Var 2) (Var 0))"
first="(PImp $a1 (PImp $a2 $a1))" second="(PImp $a1 (PImp $a2 $a2))"
goal="(PAll $token (PAll $token (PAll $token (PAnd $first $second))))"
proof="(EAllI $token (EAllI $token (EAllI $token (EAndI (EImpI $a1 (EImpI $a2 (EHyp 1))) (EImpI $a1 (EImpI $a2 (EHyp 0)))))))"
document() {
    printf '(ReplayDocument %s %s (L) (L (ReplayObligation %s (L) %s (Some %s) (Schema %s))))' \
        "$k" "$c" "$(hex "typed:$(printf '%064d' 0)")" "$1" "$2" "$(hex "$3")"
}
# law cases(@Fn<bool,@Prop> P,bool b) expects(P(true),P(false)) proves(P(b));
yes='(call 0 (decide 0 (top 0)))' no='(call 0 (decide 0 (bottom 0)))'
law="schema1 (law 0 (context 0 (fn 0 (boolean 0) (prop 0)) (boolean 0)) (given 0 (named 0 $yes) (named 0 $no)) (call 0 (ref 1)) (cases 0))"
check "$(document "$goal" "$proof" "$law")" 0 $'PROVEN 0\nCOMPLETE 1\n'
# Both premises at true: the case at false no longer follows.
check "$(document "$goal" "$proof" "${law/"(named 0 $no)"/"(named 0 $yes)"}")" 1 $'REFUSED\n'
# Premises in the other order, a conclusion without the flag, an iff.
check "$(document "$goal" "$proof" "${law/"(named 0 $yes) (named 0 $no)"/"(named 0 $no) (named 0 $yes)"}")" 1 $'REFUSED\n'
check "$(document "$goal" "$proof" "${law/"(call 0 (ref 1)) (cases"/"$yes (cases"}")" 1 $'REFUSED\n'
check "$(document "$goal" "$proof" "${law/"(call 0 (ref 1)) (cases"/"(iff 0 $yes (call 0 (ref 1))) (cases"}")" 1 $'REFUSED\n'
# A valid proof of a goal that states the case at true twice.
twice="(PAll $token (PAll $token (PAll $token (PAnd $first $first))))"
again="(EAllI $token (EAllI $token (EAllI $token (EAndI (EImpI $a1 (EImpI $a2 (EHyp 1))) (EImpI $a1 (EImpI $a2 (EHyp 1)))))))"
check "$(document "$twice" "$again" "$law")" 1 $'REFUSED\n'
# A predicate of two flags splits on both, the first flag outermost.
both='(fn 0 (boolean 0) (boolean 0) (prop 0))'
pair() { printf '(call 0 (decide 0 (%s 0)) (decide 0 (%s 0)))' "$1" "$2"; }
given="(given 0 $(pair top top) $(pair top bottom) $(pair bottom top) $(pair bottom bottom))"
pairs="schema1 (law 0 (context 0 $both (boolean 0) (boolean 0)) $given (call 0 (ref 1) (ref 2)) (cases 0))"
v() { printf '(PEq %s (Var %s) (Var 0))' "$token" "$1"; }
leaf() { printf '(PImp %s (PImp %s (PImp %s (PImp %s %s))))' "$(v 1)" "$(v 2)" "$(v 3)" "$(v 4)" "$(v "$1")"; }
hyp() { printf '(EImpI %s (EImpI %s (EImpI %s (EImpI %s (EHyp %s)))))' "$(v 1)" "$(v 2)" "$(v 3)" "$(v 4)" "$1"; }
quantified() { printf '(PAll %s (PAll %s (PAll %s (PAll %s (PAll %s %s)))))' "$token" "$token" "$token" "$token" "$token" "$1"; }
introduced() { printf '(EAllI %s (EAllI %s (EAllI %s (EAllI %s (EAllI %s %s)))))' "$token" "$token" "$token" "$token" "$token" "$1"; }
four="(PAnd (PAnd $(leaf 1) $(leaf 2)) (PAnd $(leaf 3) $(leaf 4)))"
cases="(EAndI (EAndI $(hyp 3) $(hyp 2)) (EAndI $(hyp 1) $(hyp 0)))"
check "$(document "$(quantified "$four")" "$(introduced "$cases")" "$pairs")" 0 $'PROVEN 0\nCOMPLETE 1\n'
swapped="(PAnd (PAnd $(leaf 1) $(leaf 3)) (PAnd $(leaf 2) $(leaf 4)))"
reordered="(EAndI (EAndI $(hyp 3) $(hyp 1)) (EAndI $(hyp 2) $(hyp 0)))"
check "$(document "$(quantified "$swapped")" "$(introduced "$reordered")" "$pairs")" 1 $'REFUSED\n'
# Outside the fragment (an equation of rigid values) the uniform replay alone decides.
image="schema1 (law 0 (context 0 (sort 0) (fn 0 (boolean 0) (rigid 0)) (boolean 0)) (given 0) (or 0 (eq 0 (call 1 (ref 2)) (call 1 (decide 0 (top 0)))) (eq 0 (call 1 (ref 2)) (call 1 (decide 0 (bottom 0))))) (cases 0))"
truth='(PImp PFalse PFalse)'
disjunction="(PAll $token (PAll $token (PAnd (POr $truth $a1) (POr $a1 $truth))))"
chosen="(EAllI $token (EAllI $token (EAndI (EOrI (EImpI PFalse (EHyp 0)) false) (EOrI (EImpI PFalse (EHyp 0)) true))))"
check "$(document "$disjunction" "$chosen" "$image")" 0 $'PROVEN 0\nCOMPLETE 1\n'

# SCHEMA-076. The guards in scope at a read are computed again (gcheck in
# TypedLawReplay.v), whatever goal the structural proof establishes.
identity="(PAll $token (PAll $token (PImp $a1 $a1)))"
trivial="(EAllI $token (EAllI $token (EImpI $a1 (EHyp 0))))"
ctx='(context 0 (sort 0) (seq 0 (rigid 0)) (natural 0) (rigid 0))'
bound='(lt 0 (ref 2) (size 0 (ref 1)))'
read() { printf '(eq 0 (at 0 (ref 1) %s (guard_witness %s)) (ref 3))' "$1" "$2"; }
guarded() { printf 'schema1 (law 0 %s (given 0) %s (direct 0))' "$ctx" "$1"; }
check "$(document "$identity" "$trivial" "$(guarded "(imp 0 $bound $(read '(ref 2)' 0))")")" 0 $'PROVEN 0\nCOMPLETE 1\n'
check "$(document "$identity" "$trivial" "$(guarded "(and 0 $bound $(read '(ref 2)' 0))")")" 0 $'PROVEN 0\nCOMPLETE 1\n'
check "$(document "$identity" "$trivial" "$(guarded "(or 0 (imp 0 $bound (bottom 0)) $(read '(ref 2)' 0))")")" 0 \
    $'PROVEN 0\nCOMPLETE 1\n'
check "$(document "$identity" "$trivial" "$(guarded "(and 0 (and 0 (top 0) $bound) $(read '(ref 2)' 1))")")" 0 \
    $'PROVEN 0\nCOMPLETE 1\n'
# A witness beyond the guards, of the wrong conjunct, of the second operand,
# of an unnegated disjunct, or of the bound of another index.
check "$(document "$identity" "$trivial" "$(guarded "(imp 0 $bound $(read '(ref 2)' 1))")")" 1 $'REFUSED\n'
check "$(document "$identity" "$trivial" "$(guarded "(and 0 (and 0 (top 0) $bound) $(read '(ref 2)' 0))")")" 1 \
    $'REFUSED\n'
check "$(document "$identity" "$trivial" "$(guarded "(and 0 $(read '(ref 2)' 0) $bound)")")" 1 $'REFUSED\n'
check "$(document "$identity" "$trivial" "$(guarded "(or 0 $bound $(read '(ref 2)' 0))")")" 1 $'REFUSED\n'
check "$(document "$identity" "$trivial" "$(guarded "(imp 0 $bound $(read '(nat_lit 0)' 0))")")" 1 $'REFUSED\n'
# A premise is checked in its own scope: it is no guard of the conclusion.
premised="schema1 (law 0 $ctx (given 0 $bound) $(read '(ref 2)' 0) (direct 0))"
check "$(document "$identity" "$trivial" "$premised")" 1 $'REFUSED\n'

# SCHEMA-029. Finite indices linked by the equations of their values are
# one index (index_check in TypedLawReplay.v), whatever the proven goal.
value() { printf '(eq 0 (value 0 (ref %s)) (value 0 (ref %s)))' "$1" "$2"; }
direct() { printf 'schema1 (law 0 (context 0 %s) (given 0 %s) %s (direct 0))' "$1" "$2" "$3"; }
fin='(fin 0 (ref 0))'
applied="(natural 0) (fn 0 $fin (natural 0)) $fin $fin"
check "$(document "$identity" "$trivial" "$(direct "$applied" "$(value 2 3)" '(eq 0 (call 1 (ref 2)) (call 1 (ref 3)))')")" \
    0 $'PROVEN 0\nCOMPLETE 1\n'
check "$(document "$identity" "$trivial" "$(direct "$applied" "$(value 2 2)" '(eq 0 (call 1 (ref 2)) (call 1 (ref 3)))')")" \
    1 $'REFUSED\n'
check "$(document "$identity" "$trivial" "$(direct "$applied" '(eq 0 (ref 3) (ref 2))' '(eq 0 (value 0 (ref 2)) (value 0 (ref 3)))')")" \
    0 $'PROVEN 0\nCOMPLETE 1\n'
# Through an index of another bound, never through an unrelated one.
chain="(natural 0) (natural 0) (fn 0 $fin $fin (natural 0)) $fin (fin 0 (ref 1)) $fin $fin"
pair='(eq 0 (call 2 (ref 3) (ref 6)) (call 2 (ref 5) (ref 6)))'
check "$(document "$identity" "$trivial" "$(direct "$chain" "$(value 3 4) $(value 4 5)" "$pair")")" 0 $'PROVEN 0\nCOMPLETE 1\n'
check "$(document "$identity" "$trivial" "$(direct "$chain" "$(value 3 4) $(value 4 6)" "$pair")")" 1 $'REFUSED\n'
# A predicate at linked arguments.
carried="(natural 0) (fn 0 $fin (prop 0)) $fin $fin"
check "$(document "$identity" "$trivial" "$(direct "$carried" "$(value 2 3) (call 1 (ref 2))" '(call 1 (ref 3))')")" \
    0 $'PROVEN 0\nCOMPLETE 1\n'
check "$(document "$identity" "$trivial" "$(direct "$carried" "$(value 2 2) (call 1 (ref 2))" '(call 1 (ref 3))')")" \
    1 $'REFUSED\n'
echo "typed replay boundary: $count cases"
