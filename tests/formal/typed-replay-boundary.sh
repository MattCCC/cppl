#!/usr/bin/env bash
# SPEC: SCHEMA-007 SCHEMA-060 SCHEMA-076 SCHEMA-086 SCHEMA-087 SCHEMA-088 SCHEMA-089 SCHEMA-091 CXXTYPE-016
# SPEC: COLLTERM-001 COLLTERM-002 COLLTERM-003 COLLTERM-004 SCHEMA-014 SCHEMA-028 SCHEMA-031 CXXTYPE-015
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
# SCHEMA-009,026. Specialize a universal implication at the arbitrary
# variable of the goal. The same proof cannot specialize at a fixed key.
selected_fact='(imp 0 (eq 0 (ref 3) (ref 1)) (imp 0 (eq 0 (ref 3) (ref 2)) (bottom 0)))'
selected_ctx='(context 0 (sort 0) (rigid 0) (rigid 0))'
selected_hs="(given 0 (named 0 (all 0 (rigid 0) $selected_fact)))"
selected_goal="(all 0 (rigid 0) (and 0 $selected_fact $selected_fact))"
selection="schema1 (law 0 $selected_ctx $selected_hs $selected_goal (focus 0 (direct 0) (instance 0 (ref 3))))"
a3="(PEq $token (Var 3) (Var 0))"
edge="(PImp $a1 (PImp $a2 PFalse))"
selected="(PImp $a3 (PImp $edge (PAnd $edge $edge)))"
applied="(EImpI $a3 (EImpI $edge (EAndI (EHyp 0) (EHyp 0))))"
for _ in 1 2 3 4; do
    selected="(PAll $token $selected)"
    applied="(EAllI $token $applied)"
done
check "$(document "$selected" "$applied" "$selection")" 0 $'PROVEN 0\nCOMPLETE 1\n'
for replacement in '(instance 0 (ref 1))' '(instance 0 (ref 0))' '(instance 1 (ref 3))' '(instance 0 (ref 4))'; do
    check "$(document "$selected" "$applied" "${selection/"(instance 0 (ref 3))"/"$replacement"}")" 1 $'REFUSED\n'
done
check "$(document "$selected" "$applied" "${selection/"(ref 2)"/"(ref 1)"}")" 1 $'REFUSED\n'
# An outer key is a valid specialization when the goal actually uses it.
outer_ctx='(context 0 (sort 0) (rigid 0) (rigid 0) (rigid 0))'
outer_hs=${selected_hs//"(ref 3)"/"(ref 4)"}
outer_selection="schema1 (law 0 $outer_ctx $outer_hs $selected_goal (focus 0 (direct 0) (instance 0 (ref 3))))"
check "$(document "$selected" "$applied" "$outer_selection")" 0 $'PROVEN 0\nCOMPLETE 1\n'
check "$(document "$selected" "$applied" "${outer_selection/"(instance 0 (ref 3))"/"(instance 0 (ref 4))"}")" 1 $'REFUSED\n'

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
# A read of a row: the row's bound is one guard, and the row is itself read
# under its own guard, in that bound and in the read alike.
matrix='(context 0 (sort 0) (seq 0 (seq 0 (rigid 0))) (natural 0) (natural 0) (rigid 0))'
row() { printf '(at 0 (ref 1) (ref 2) (guard_witness %s))' "$1"; }
rows() {
    printf 'schema1 (law 0 %s (given 0) (imp 0 %s (imp 0 (lt 0 (ref 3) (size 0 %s)) ' "$matrix" "$bound" "$(row "$1")"
    printf '(and 0 (eq 0 (at 0 %s (ref 3) (guard_witness 1)) (ref 4)) (eq 0 %s %s)))) (direct 0))' "$(row "$2")" "$(row "$3")" "$(row 0)"
}
check "$(document "$identity" "$trivial" "$(rows 0 0 0)")" 0 $'PROVEN 0\nCOMPLETE 1\n'
check "$(document "$identity" "$trivial" "$(rows 1 0 0)")" 1 $'REFUSED\n'
check "$(document "$identity" "$trivial" "$(rows 0 1 0)")" 1 $'REFUSED\n'
check "$(document "$identity" "$trivial" "$(rows 0 0 1)")" 1 $'REFUSED\n'
# Keep the row reads valid while changing only the guard or index of
# the outer read. It needs the bound on the column of that same row.
cells=$(rows 0 0 0)
for bad in "${cells/guard_witness 1/guard_witness 0}" \
           "${cells/guard_witness 1/guard_witness 2}" \
           "${cells/"(ref 3) (guard_witness 1)"/"(ref 2) (guard_witness 1)"}"; do
    check "$(document "$identity" "$trivial" "$bad")" 1 $'REFUSED\n'
done
# The same valid bound can occur twice. The row need not name the
# same occurrence in both the bound and read of the column.
duplicate=${cells/"(imp 0 $bound"/"(imp 0 (and 0 $bound $bound)"}
duplicate=${duplicate/guard_witness 1/guard_witness 2}
duplicate=${duplicate/"(eq 0 (at 0 $(row 0)"/"(eq 0 (at 0 $(row 1)"}
check "$(document "$identity" "$trivial" "$duplicate")" 0 $'PROVEN 0\nCOMPLETE 1\n'
# Check an index obtained by a read, also underneath a map guard.
indices='(context 0 (seq 0 (natural 0)) (map 0 (natural 0) (natural 0)) (natural 0))'
indirect() {
    local k="(at 0 (ref 0) (ref 2) (guard_witness $1))"
    local p="(contains 0 (ref 1) $k)"
    local v="(at 0 (ref 1) $k (guard_witness $2))"
    printf 'schema1 (law 0 %s (given 0) (imp 0 (lt 0 (ref 2) (size 0 (ref 0))) (imp 0 %s (eq 0 %s %s))) (direct 0))' \
        "$indices" "$p" "$v" "$v"
}
check "$(document "$truth" '(EImpI PFalse (EHyp 0))' "$(indirect 0 1)")" 0 $'PROVEN 0\nCOMPLETE 1\n'
check "$(document "$truth" '(EImpI PFalse (EHyp 0))' "$(indirect 0 0)")" 1 $'REFUSED\n'
check "$(document "$truth" '(EImpI PFalse (EHyp 0))' "$(indirect 1 1)")" 1 $'REFUSED\n'
# COLLTERM-001. The body of a segment sees the guard of its `within`, after the
# guards that enclose the term.
segment() {
    printf '(eq 0 (sequence_of 0 (rigid 0) (segment 0 (size 0 (ref 1)) (lambda 0 (params 0 (natural 0)) '
    printf '(within 0 %s (at 0 (ref 1) (ref 4) (guard_witness %s)))))) (ref 1))' "$1" "$2"
}
own='(lt 0 (ref 4) (size 0 (ref 1)))'
check "$(document "$identity" "$trivial" "$(guarded "$(segment "$own" 0)")")" 0 $'PROVEN 0\nCOMPLETE 1\n'
check "$(document "$identity" "$trivial" "$(guarded "(imp 0 $bound $(segment "$own" 1))")")" 0 $'PROVEN 0\nCOMPLETE 1\n'
# A witness beyond the guard, the guard of another index, the enclosing guard,
# and the guard of a segment for a read outside its body.
check "$(document "$identity" "$trivial" "$(guarded "$(segment "$own" 1)")")" 1 $'REFUSED\n'
check "$(document "$identity" "$trivial" "$(guarded "$(segment "$bound" 0)")")" 1 $'REFUSED\n'
check "$(document "$identity" "$trivial" "$(guarded "(imp 0 $bound $(segment "$own" 0))")")" 1 $'REFUSED\n'
check "$(document "$identity" "$trivial" "$(guarded "(and 0 $(segment "$own" 0) $(read '(ref 2)' 0))")")" 1 $'REFUSED\n'

# SCHEMA-029. Finite indices linked by the equations of their values are
# one index (index_check in TypedLawReplay.v), whatever the proven goal.
value() { printf '(eq 0 (value 0 (ref %s)) (value 0 (ref %s)))' "$1" "$2"; }
direct() { printf 'schema1 (law 0 (context 0 %s) (given 0 %s) %s (direct 0))' "$1" "$2" "$3"; }
# CXXTYPE-015, SCHEMA-014. Keep the same proof of truth and change
# individual slots. Binding both reads to another sequence even preserves
# the guard. It does not show that the existential supplies the reads.
listing_ctx='(sort 0) (set 0 (rigid 0)) (rigid 0) (seq 0 (rigid 0)) (natural 0)'
listing() {
    local contains="(contains 0 (ref 1) (ref $1))"
    local lt="(lt 0 (ref $2) (size 0 (ref $3)))"
    local at="(at 0 (ref $3) (ref $2) (guard_witness 1))"
    local hit="(some 0 (natural 0) (and 0 $lt (eq 0 $at (ref $4))))"
    direct "$listing_ctx" '' "(some 0 (seq 0 (rigid 0)) (all 0 (rigid 0) (imp 0 $contains $hit)))"
}
listing_truth='(PImp PFalse PFalse)'
listing_proof='(EImpI PFalse (EHyp 0))'
# Check a construction even when the equation itself is reflexive.
construction() {
    local q="(eq 0 $1 $1)" raw expected=$'PROVEN 0\nCOMPLETE 1\n'
    if [[ $2 == 1 ]]; then expected=$'REFUSED\n'; fi
    if [[ ${3:-} == nested ]]; then q="(all 0 (natural 0) $q)"; fi
    if [[ ${3:-} == empty ]]; then q="(eq 0 (size 0 $1) (nat_lit 0))"; fi
    raw=$(direct '(natural 0) (set 0 (natural 0))' '' "$q")
    check "$(document "$listing_truth" "$listing_proof" "$raw")" "$2" "$expected"
}
tabulate() {
    printf '(sequence_of 0 (natural 0) (segment 0 %s (lambda 0 (params 0 %s) (within 0 (lt 0 (ref %s) %s) (nat_lit 0)))))' \
        "$1" "${4:-(natural 0)}" "$2" "$3"
}
construction "$(tabulate '(ref 0)' 2 '(ref 0)')" 0
construction "$(tabulate '(ref 0)' 2 '(nat_lit 0)')" 1
construction "$(tabulate '(ref 0)' 3 '(ref 0)')" 0 nested
construction "$(tabulate '(ref 0)' 2 '(ref 0)')" 1 nested
construction "$(tabulate '(ref 0)' 2 '(ref 0)' '(integer 0)')" 1
# The inner segment binds its index once outside and again underneath
# the outer segment's read function. Only its local slot moves.
length="(size 0 $(tabulate '(ref 0)' 2 '(ref 0)'))"
lifted="(size 0 $(tabulate '(ref 0)' 3 '(ref 0)'))"
construction "$(tabulate "$length" 2 "$lifted")" 0
construction "$(tabulate "$length" 2 '(nat_lit 0)')" 1
small='(sequence_of 0 (natural 0))'
part='(segment 0 (nat_lit 0) (lambda 0 (params 0 (natural 0)) (within 0 (lt 0 (ref 2) (nat_lit 0)) (ref 0))))'
construction "$small" 0
for ((j=0; j<64; j++)); do small="${small%)} $part)"; done
construction "$small" 0 empty
construction "${small%)} $part)" 1 empty
predicate() { printf '(lambda 0 (params 0 (natural 0)) %s)' "$1"; }
set_term() { printf '(set_of 0 (natural 0) %s)' "$(predicate "$1")"; }
map_term() {
    printf '(map_of 0 (natural 0) (natural 0) %s %s)' "$(predicate "$1")" "$(predicate "(within 0 $2 (ref 0))")"
}
member='(contains 0 (ref 1) (ref 2))'
fixed='(eq 0 (ref 0) (ref 2))'
free='(eq 0 (ref 2) (ref 2))'
finite="(or 0 (and 0 $free $member) $fixed)"
construction "$(set_term "$finite")" 0
construction "$(set_term "(and 0 $fixed (top 0))")" 0
construction "$(set_term "(or 0 (bottom 0) $free)")" 1
construction "$(set_term '(contains 0 (ref 1) (ref 0))')" 1
construction "$(set_term '(eq 0 (ref 2) (add 0 (ref 0) (ref 2)))')" 1
construction "$(set_term '(eq 0 (ref 3) (ref 0))')" 0 nested
construction "$(set_term "$member")" 1 nested
construction "$(map_term "$finite" "$finite")" 0
construction "$(map_term "$finite" "$member")" 1
construction "$(map_term "$free" "$free")" 1
construction "$(map_term "$member" "$member")" 0
# COLLTERM-001 to COLLTERM-003, SCHEMA-018. Hold the structural proof
# fixed and spell only one side through an earlier helper. A definition
# has its own slots, including when a second helper permutes the actuals.
defined_term() {
    local raw expected=$'PROVEN 0\nCOMPLETE 1\n'
    if [[ $3 == 1 ]]; then expected=$'REFUSED\n'; fi
    raw=$(direct '(natural 0) (set 0 (natural 0))' '' "(eq 0 $1 $1)")
    raw="${raw%)} (definitions 0 $2))"
    check "$(document "$listing_truth" "$listing_proof" "$raw")" "$3" "$expected"
}
defined_constructions() {
    local identity alt belongs flipped call
    identity='(definition 0 (name_id 0) (context 0 (natural 0)) (natural 0) (ref 0))'
    alt='(use 0 (ref 0))'
    defined_term "$(tabulate "$alt" 2 '(ref 0)')" "$identity" 0
    defined_term "$(tabulate "$alt" 2 '(nat_lit 0)')" "$identity" 1
    defined_term "$(tabulate '(ref 0)' 2 '(use 0 (ref 2))')" "$identity" 1
    defined_term "$(tabulate '(use 1 (ref 0))' 2 '(ref 0)')" "$identity" 1
    defined_term "$(tabulate '(use 0 (ref 0) (ref 0))' 2 '(ref 0)')" "$identity" 1
    belongs='(definition 0 (name_belongs 0) (context 0 (set 0 (natural 0)) (natural 0)) (prop 0) (contains 0 (ref 0) (ref 1)))'
    flipped='(definition 0 (name_in 0) (context 0 (natural 0) (set 0 (natural 0))) (prop 0) (use 0 (ref 1) (ref 0)))'
    call='(use 1 (ref 2) (ref 1))'
    defined_term "$(map_term "$call" "$member")" "$belongs $flipped" 0
    defined_term "$(map_term "$member" "$call")" "$belongs $flipped" 0
    defined_term "$(map_term "$call" "$fixed")" "$belongs $flipped" 1
    defined_term "$(set_term '(use 1 (ref 0) (ref 1))')" "$belongs $flipped" 1
    defined_term "$(set_term "$call")" "$belongs ${flipped/use 0/use 1}" 1
}
defined_constructions
# SCHEMA-076, COLLTERM-001 to COLLTERM-003. Both bounds are in
# scope. Repeating the same read may use either proof of its bound,
# but a valid read of another element does not have the same value.
guarded_construction() {
    local raw expected=$'PROVEN 0\nCOMPLETE 1\n'
    if [[ $2 == 1 ]]; then expected=$'REFUSED\n'; fi
    raw=$(direct '(seq 0 (natural 0)) (natural 0)' '' "(imp 0 $bounds (eq 0 $1 $1))")
    check "$(document "$listing_truth" "$listing_proof" "$raw")" "$2" "$expected"
}
guarded_lengths() {
    local nonempty bound bounds first same next fixed other
    nonempty='(lt 0 (nat_lit 0) (size 0 (ref 0)))'
    bound='(lt 0 (ref 1) (size 0 (ref 0)))'
    bounds="(and 0 $nonempty (and 0 $nonempty $bound))"
    first='(at 0 (ref 0) (nat_lit 0) (guard_witness 0))'
    same='(at 0 (ref 0) (nat_lit 0) (guard_witness 1))'
    next='(at 0 (ref 0) (ref 1) (guard_witness 2))'
    guarded_construction "$(tabulate "$first" 2 "$same")" 0
    guarded_construction "$(tabulate "$first" 2 "$next")" 1
    guarded_construction "$(tabulate "$first" 2 '(nat_lit 1)')" 1
    guarded_construction "$(tabulate "$first" 2 "${same/guard_witness 1/guard_witness 2}")" 1
    fixed="(eq 0 (ref 2) $first)"
    other="(eq 0 (ref 2) $next)"
    guarded_construction "$(map_term "$fixed" "(eq 0 (ref 2) $same)")" 0
    guarded_construction "$(map_term "$fixed" "$other")" 1
    guarded_construction "$(set_term "(eq 0 $first $same)")" 1
    guarded_construction "$(set_term "(or 0 $fixed (eq 0 $first $next))")" 1
}
guarded_lengths
# A named premise uses its original position, including unnamed slots.
# A branch contributes one condition, even if it is a conjunction.
# Neither namespace is part of the ordinary guard stack.
scoped_lengths() {
    local bound first named term raw premise nested expected case_read
    bound='(lt 0 (nat_lit 0) (size 0 (ref 0)))'
    first='(at 0 (ref 0) (nat_lit 0) (witness 1))'
    named="(named 0 $bound)"
    scoped() {
        expected=$'PROVEN 0\nCOMPLETE 1\n'
        if [[ $3 == 1 ]]; then expected=$'REFUSED\n'; fi
        term=$(tabulate "$1" 2 "$2")
        raw=$(direct '(seq 0 (natural 0)) (natural 0)' "$premise" "(eq 0 $term $term)")
        check "$(document "$listing_truth" "$listing_proof" "$raw")" "$3" "$expected"
    }
    premise="$bound $named $named"
    scoped "$first" "${first/witness 1/witness 2}" 0
    scoped "$first" '(nat_lit 0)' 1
    scoped "$first" "${first/witness 1/witness 0}" 1
    scoped "$first" "${first/witness 1/witness 3}" 1
    scoped "$first" "${first/witness 1/case_witness 1}" 1
    premise="$bound (named 0 (lt 0 (ref 1) (size 0 (ref 0))))"
    scoped "$first" "$first" 1
    premise="(eq 0 $first $first) $named"
    scoped '(ref 1)' '(ref 1)' 1
    premise=
    case_read=${first/witness 1/case_witness 0}
    nested="(branch 0 $bound (branch 0 (top 0) $case_read (nat_lit 0)) (nat_lit 0))"
    scoped "$nested" "$nested" 0
    scoped "$nested" '(nat_lit 0)' 1
    scoped "$nested" "${nested/case_witness 0/case_witness 1}" 1
    scoped "$nested" "${nested/case_witness 0/guard_witness 0}" 1
    scoped "$nested" "${nested/branch 0/choice 0}" 1
    nested="(branch 0 $bound (nat_lit 0) $case_read)"
    scoped "$nested" "$nested" 1
    nested="(branch 0 (and 0 $bound $bound) $case_read (nat_lit 0))"
    scoped "$nested" "$nested" 1
    nested="(branch 0 (and 0 $bound $bound) (branch 0 $bound ${case_read/case_witness 0/case_witness 1} (nat_lit 0)) (nat_lit 0))"
    scoped "$nested" "$nested" 0
}
scoped_lengths
# A map witness must identify both this receiver and this key.
scoped_map() {
    local raw expected=$'PROVEN 0\nCOMPLETE 1\n' m ctx entry term
    m='(map 0 (natural 0) (natural 0))'
    ctx="$m $m (natural 0) (natural 0)"
    entry='(at 0 (ref 0) (ref 2) (witness 0))'
    term=$(tabulate "$entry" 4 "$entry")
    raw=$(direct "$ctx" "(named 0 (contains 0 (ref $1) (ref $2)))" "(eq 0 $term $term)")
    if [[ $3 == 1 ]]; then expected=$'REFUSED\n'; fi
    check "$(document "$listing_truth" "$listing_proof" "$raw")" "$3" "$expected"
}
scoped_map 0 2 0
scoped_map 1 2 1
scoped_map 0 3 1
# SCHEMA-011. The equality must run from the declared size to the
# requested size. A later transport starts at the preceding destination.
transport_sizes() {
    local ctx eq rev first next raw named expected guard bound repeated
    ctx='(natural 0) (natural 0) (sized 0 (integer 0) (ref 0))'
    eq='(eq 0 (ref 0) (ref 1))'
    rev='(eq 0 (ref 1) (ref 0))'
    first='(transport 0 (ref 2) (ref 1) (witness 0))'
    sized_check() {
        raw=$(direct "$ctx" "$1" "$2")
        expected=$'PROVEN 0\nCOMPLETE 1\n'
        if [[ $3 == 1 ]]; then expected=$'REFUSED\n'; fi
        check "$(document "$listing_truth" "$listing_proof" "$raw")" "$3" "$expected"
    }
    named="(named 0 $eq)"
    sized_check "$named" "(eq 0 (size 0 $first) (ref 1))" 0
    sized_check "(named 0 $rev)" "(eq 0 (size 0 $first) (ref 1))" 1
    sized_check "$eq" "(eq 0 (size 0 $first) (ref 1))" 1
    sized_check "$named" "(eq 0 (size 0 ${first/(ref 1)/(ref 0)}) (ref 0))" 1
    sized_check "(named 0 (eq 0 (ref 1) (ref 1)))" "(eq 0 (size 0 $first) (ref 1))" 1
    next="(transport 0 $first (ref 0) (witness 1))"
    sized_check "$named (named 0 $rev)" "(eq 0 (size 0 $next) (ref 0))" 0
    sized_check "$named $named" "(eq 0 (size 0 $next) (ref 0))" 1
    guard=${first/witness/guard_witness}
    sized_check "" "(imp 0 $eq (eq 0 (size 0 $guard) (ref 1)))" 0
    sized_check "" "(imp 0 $rev (eq 0 (size 0 $guard) (ref 1)))" 1
    sized_check "" "(imp 0 $eq (eq 0 (size 0 ${guard/guard_witness 0/guard_witness 1}) (ref 1)))" 1
    bound="(lt 0 (nat_lit 0) (size 0 $guard))"
    repeated="(at 0 ${guard/guard_witness 0/guard_witness 1} (nat_lit 0) (guard_witness 2))"
    sized_check "" "(imp 0 (and 0 $eq $eq) (imp 0 $bound (eq 0 $repeated $repeated)))" 0
    sized_check "" "(imp 0 (and 0 $eq $rev) (imp 0 $bound (eq 0 $repeated $repeated)))" 1
    sized_check "" "(imp 0 (and 0 $eq $eq) (imp 0 $bound (eq 0 $repeated ${repeated/guard_witness 2/guard_witness 0})))" 1
    guard=${first/witness/case_witness}
    sized_check "" "(eq 0 (branch 0 $eq (size 0 $guard) (ref 1)) (ref 1))" 0
    sized_check "" "(eq 0 (branch 0 $rev (size 0 $guard) (ref 1)) (ref 1))" 1
    ctx='(natural 0) (natural 0) (seq 0 (integer 0))'
    sized_check "$named" "(eq 0 (size 0 $first) (ref 1))" 1
    # A transport preserves the ordered terms, including operations and
    # their operands. The two sides must independently have sort @N.
    local src dst swap change
    src='(add 0 (ref 0) (nat_lit 1))'
    dst='(mul 0 (ref 1) (nat_lit 2))'
    ctx="(natural 0) (natural 0) (sized 0 (integer 0) $src)"
    first="(transport 0 (ref 2) $dst (witness 0))"
    eq="(eq 0 $src $dst)"
    swap='(add 0 (nat_lit 1) (ref 0))'
    change='(add 0 (ref 1) (nat_lit 2))'
    sized_check "(named 0 $eq)" "(eq 0 (size 0 $first) $dst)" 0
    sized_check "(named 0 (eq 0 $swap $dst))" "(eq 0 (size 0 $first) $dst)" 1
    sized_check "(named 0 (eq 0 $src $change))" "(eq 0 (size 0 $first) $dst)" 1
    guard=${first/witness/guard_witness}
    sized_check "" "(imp 0 $eq (eq 0 (size 0 $guard) $dst))" 0
    sized_check "" "(imp 0 (eq 0 $src $change) (eq 0 (size 0 $guard) $dst))" 1
    guard=${first/witness/case_witness}
    sized_check "" "(eq 0 (branch 0 $eq (size 0 $guard) $dst) $dst)" 0
    sized_check "" "(eq 0 (branch 0 (eq 0 $swap $dst) (size 0 $guard) $dst) $dst)" 1
    ctx="(integer 0) (natural 0) (sized 0 (integer 0) $src)"
    sized_check "(named 0 $eq)" "(eq 0 (size 0 $first) $dst)" 1
    ctx="(natural 0) (integer 0) (sized 0 (integer 0) $src)"
    sized_check "(named 0 $eq)" "(eq 0 (size 0 $first) $dst)" 1
    ctx="(natural 0) (seq 0 (natural 0)) (sized 0 (integer 0) $src)"
    dst='(size 0 (ref 1))'
    first="(transport 0 (ref 2) $dst (witness 0))"
    sized_check "(named 0 (eq 0 $src $dst))" "(eq 0 (size 0 $first) $dst)" 0
    sized_check "(named 0 (eq 0 $src (size 0 (ref 2))))" "(eq 0 (size 0 $first) $dst)" 1
    ctx="(natural 0) (natural 0) (sized 0 (integer 0) $src)"
    sized_check "(named 0 (eq 0 $src $dst))" "(eq 0 (size 0 $first) $dst)" 1
    for dst in '(sub 0 (ref 0) (ref 1))' '(int_lit 0)' '(mul 0 (ref 1) (int_lit 1))'; do
        first="(transport 0 (ref 2) $dst (witness 0))"
        sized_check "(named 0 (eq 0 $src $dst))" "(eq 0 (size 0 $first) $dst)" 1
    done
}
transport_sizes
# A helper body has its own guard scope even if its caller is guarded.
guarded_helper() {
    local raw expected=$'PROVEN 0\nCOMPLETE 1\n' f body
    if [[ $2 == 1 ]]; then expected=$'REFUSED\n'; fi
    body="(choice 0 (lt 0 (ref 1) (size 0 (ref 0))) (at 0 (ref 0) (ref 1) (guard_witness $1)) (nat_lit 0))"
    f="(definition 0 (name_get 0) (context 0 (seq 0 (natural 0)) (natural 0)) (natural 0) $body)"
    raw=$(direct '(seq 0 (natural 0)) (natural 0)' '' '(eq 0 (use 0 (ref 0) (ref 1)) (use 0 (ref 0) (ref 1)))')
    raw="${raw%)} (definitions 0 $f))"
    check "$(document "$listing_truth" "$listing_proof" "$raw")" "$2" "$expected"
}
guarded_helper 0 0
guarded_helper 1 1
construction "$(set_term "(or 0 $member $free)")" 1
construction "$(set_term "(and 0 $free $free)")" 1
construction "$(set_term '(eq 0 (ref 2) (ref 0))')" 0
check "$(document "$listing_truth" "$listing_proof" "$(listing 6 7 5 6)")" 0 $'PROVEN 0\nCOMPLETE 1\n'
for altered in "$(listing 2 7 5 6)" "$(listing 6 4 5 6)" "$(listing 6 7 3 6)" "$(listing 6 7 5 2)"; do
    check "$(document "$listing_truth" "$listing_proof" "$altered")" 1 $'REFUSED\n'
done
check "$(document "$identity" "$trivial" "$(listing 6 7 5 6)")" 1 $'REFUSED\n'

# A named propositional premise survives reduction of the listing to
# truth. Neither merging its atoms nor dropping it preserves the goal.
listing_guarded() {
    local listing_ctx="$listing_ctx (prop 0) (prop 0)" raw
    raw=$(listing 8 9 "$1" 8)
    printf '%s' "${raw/"(given 0 )"/"(given 0 (named 0 (and 0 (ref 5) (ref $2))))"}"
}
listing_goal="(PAll $token (PAll $token (PAll $token (PImp (PAnd $a1 $a2) $listing_truth))))"
listing_intro="(EAllI $token (EAllI $token (EAllI $token (EImpI (PAnd $a1 $a2) $listing_proof))))"
check "$(document "$listing_goal" "$listing_intro" "$(listing_guarded 7 6)")" 0 $'PROVEN 0\nCOMPLETE 1\n'
check "$(document "$listing_goal" "$listing_intro" "$(listing_guarded 7 5)")" 1 $'REFUSED\n'
check "$(document "$listing_goal" "$listing_intro" "$(listing_guarded 7 2)")" 1 $'REFUSED\n'
check "$(document "$listing_goal" "$listing_intro" "$(listing_guarded 7 8)")" 1 $'REFUSED\n'
check "$(document "$listing_goal" "$listing_intro" "$(listing_guarded 3 6)")" 1 $'REFUSED\n'
check "$(document "$listing_truth" "$listing_proof" "$(listing_guarded 7 6)")" 1 $'REFUSED\n'

# A rigid map needs a reflected decision. A definition uses its own
# two formal slots, while the inline version opens after the map.
key_type='(rigid 0)'
key_fn="(fn 0 $key_type $key_type (boolean 0))"
key_ctx="(sort 0) $key_fn (map 0 $key_type (natural 0))"
key_body="(eq 0 (at 0 (ref 3) (ref 5) (guard_witness 1)) (ref 4))"
key_hit="(some 0 (natural 0) (and 0 (lt 0 (ref 5) (size 0 (ref 3))) $key_body))"
key_all="(all 0 $key_type (imp 0 (contains 0 (ref 2) (ref 4)) $key_hit))"
key_list="(some 0 (seq 0 $key_type) $key_all)"
key_goal="(PAll $token (PAll $token (PImp $a1 $listing_truth)))"
key_intro="(EAllI $token (EAllI $token (EImpI $a1 $listing_proof)))"
decision() {
    local args="(ref $1) (ref $2)"
    printf '(all 0 %s (all 0 %s (iff 0 (holds 0 (call 1 %s)) (eq 0 %s))))' "$key_type" "$key_type" "$args" "$args"
}
key_inline=$(direct "$key_ctx" "(named 0 $(decision 3 4))" "$key_list")
key_use="(named 0 (use 0 (ref 0) (ref 1)))"
key_def="(definition 0 (name_compare 0) (context 0 (sort 0) $key_fn) (prop 0) $(decision 2 3))"
key_named="schema1 (law 0 (context 0 $key_ctx) (given 0 $key_use) $key_list (direct 0) (definitions 0 $key_def))"
for right in "$key_inline" "$key_named"; do
    check "$(document "$key_goal" "$key_intro" "$right")" 0 $'PROVEN 0\nCOMPLETE 1\n'
    check "$(document "$listing_truth" "$listing_proof" "$right")" 1 $'REFUSED\n'
    for changed in "${right/"(iff 0"/"(imp 0"}" "${right/"(call 1"/"(call 0"}" \
        "${right/"(boolean 0)"/"(natural 0)"}" "${right/"(guard_witness 1)) (ref 4)"/"(guard_witness 1)) (ref 3)"}"; do
        check "$(document "$key_goal" "$key_intro" "$changed")" 1 $'REFUSED\n'
    done
done
for changed in "${key_named/"(use 0"/"(use 1"}" "${key_named/"(ref 0) (ref 1)"/"(ref 0) (ref 2)"}" \
    "${key_named/"(eq 0 (ref 2) (ref 3))"/"(eq 0 (ref 3) (ref 2))"}" \
    "${key_inline/"(eq 0 (ref 3) (ref 4))"/"(eq 0 (ref 2) (ref 3))"}"; do
    check "$(document "$key_goal" "$key_intro" "$changed")" 1 $'REFUSED\n'
done

# SCHEMA-014, SCHEMA-028. The key decision lies between two ordinary
# premises. The last premise reuses the first proposition, never the
# decision, in either spelling of the reflection.
mixed_ctx="(sort 0) (prop 0) (prop 0) $key_fn (map 0 $key_type (natural 0))"
mixed_read='(eq 0 (at 0 (ref 5) (ref 7) (guard_witness 1)) (ref 6))'
mixed_hit="(some 0 (natural 0) (and 0 (lt 0 (ref 7) (size 0 (ref 5))) $mixed_read))"
mixed_list="(some 0 (seq 0 $key_type) (all 0 $key_type (imp 0 (contains 0 (ref 4) (ref 6)) $mixed_hit)))"
mixed_goal="(PImp $a2 (PImp $a3 (PImp (PAnd $a1 $a2) $listing_truth)))"
mixed_proof="(EImpI $a2 (EImpI $a3 (EImpI (PAnd $a1 $a2) $listing_proof)))"
for _ in 1 2 3 4; do
    mixed_goal="(PAll $token $mixed_goal)"
    mixed_proof="(EAllI $token $mixed_proof)"
done
mixed_inline=$(decision 5 6)
for reflection in "${mixed_inline/"(call 1"/"(call 3"}" '(use 0 (ref 0) (ref 3))'; do
    defs=''
    if [[ $reflection == '(use '* ]]; then defs=" (definitions 0 $key_def)"; fi
    hs="(named 0 (ref 1)) (named 0 $reflection) (named 0 (and 0 (ref 2) (ref 1)))"
    mixed="schema1 (law 0 (context 0 $mixed_ctx) (given 0 $hs) $mixed_list (direct 0)$defs)"
    check "$(document "$mixed_goal" "$mixed_proof" "$mixed")" 0 $'PROVEN 0\nCOMPLETE 1\n'
    check "$(document "$key_goal" "$key_intro" "$mixed")" 1 $'REFUSED\n'
    for changed in "${mixed/"(and 0 (ref 2) (ref 1))"/"(and 0 (ref 2) (ref 2))"}" \
        "${mixed/"(named 0 (ref 1)) (named 0 $reflection)"/"(named 0 $reflection) (named 0 (ref 1))"}" \
        "${mixed/"(iff 0"/"(imp 0"}" "${mixed/"(named 0 $reflection)"/}" \
        "${mixed/"(size 0 (ref 5))"/"(size 0 (ref 4))"}"; do
        check "$(document "$mixed_goal" "$mixed_proof" "$changed")" 1 $'REFUSED\n'
    done
done

# SCHEMA-060, CXXTYPE-016. A fixed key cannot supply either direction
# of a domain comparison. A redundant fixed-key premise is harmless.
domain_member() { printf '(contains 0 (ref %s) (ref %s))' "$1" "${2:-4}"; }
inclusion() {
    printf '(all 0 (natural 0) (%s 0 %s %s))' "$1" "$(domain_member "$2" "${4:-4}")" "$(domain_member "$3" "${4:-4}")"
}
set_type='(set 0 (natural 0))'
set_ctx="$set_type $set_type $set_type (natural 0)"
set_case() {
    check "$(document "$identity" "$trivial" "$(direct "$set_ctx" "$1" '(eq 0 (ref 0) (ref 1))')")" "$2" "$3"
}
domain_pair=$(inclusion iff 0 1)
fixed_pair=$(inclusion iff 0 1 3)
set_case "$domain_pair" 0 $'PROVEN 0\nCOMPLETE 1\n'
set_case "$fixed_pair (named 0 $(inclusion iff 1 0))" 0 $'PROVEN 0\nCOMPLETE 1\n'
set_case "(and 0 $(inclusion imp 1 0) $(inclusion imp 0 1))" 0 $'PROVEN 0\nCOMPLETE 1\n'
for altered in "$fixed_pair" "$(inclusion imp 0 1)" "$(inclusion imp 1 0)" \
    "$(inclusion imp 0 1) $(inclusion imp 1 2)" "$(inclusion iff 2 0)" "$(inclusion imp 0 1) $fixed_pair"; do
    set_case "$altered" 1 $'REFUSED\n'
done

# setUnderBinder. A key local to the outer premise and the next
# collection parameter have the same slot number in different scopes.
under_binder() {
    local goal="(all 0 $3 (imp 0 $4 (eq 0 (ref 0) (ref $5))))"
    check "$(document "$identity" "$trivial" "$(direct "$1" "$2" "$goal")")" "$6" "$7"
}
under_binder "$set_type" '' "$set_type" "$(inclusion iff 1 0 2)" 1 0 $'PROVEN 0\nCOMPLETE 1\n'
under_binder "$set_type" '' "$set_type" "$(inclusion imp 1 0 2)" 1 1 $'REFUSED\n'
outside="$set_type $set_type (natural 0)"
under_binder "$outside" "$(inclusion imp 0 1 3)" "$set_type" "$(inclusion imp 1 0)" 1 0 $'PROVEN 0\nCOMPLETE 1\n'
under_binder "$outside" "$(inclusion imp 0 1 3)" "$set_type" "$(inclusion imp 1 0 2)" 1 1 $'REFUSED\n'
under_binder "$outside" "$(inclusion iff 0 3 3)" "$set_type" '(top 0)' 3 1 $'REFUSED\n'
under_binder "$outside" "$domain_pair" "$set_type" '(top 0)' 1 1 $'REFUSED\n'

# Maps also need reads of exactly the maps and the universal key in the guards.
map_type='(map 0 (natural 0) (integer 0))'
map_ctx="$map_type $map_type $map_type (natural 0)"
map_reads() {
    local k=${3:-4} first=${4:-0}
    printf '(all 0 (natural 0) (imp 0 (and 0 %s %s) (eq 0 (at 0 (ref %s) (ref %s) (guard_witness %s)) (at 0 (ref %s) (ref %s) (guard_witness %s)))))' \
        "$(domain_member "$1" "$k")" "$(domain_member "$2" "$k")" "$1" "$k" "$first" "$2" "$k" "$((first + 1))"
}
map_case() {
    check "$(document "$identity" "$trivial" "$(direct "$map_ctx" "$1" '(eq 0 (ref 0) (ref 1))')")" "$2" "$3"
}
map_case "$domain_pair $(map_reads 1 0)" 0 $'PROVEN 0\nCOMPLETE 1\n'
# The first conjunct occupies guard slot zero.
under_binder "$map_type $map_type (natural 0)" '' "$map_type" \
    "(and 0 $(inclusion iff 0 3) $(map_reads 3 0 4 1))" 3 0 $'PROVEN 0\nCOMPLETE 1\n'
for altered in "$(map_reads 1 0 4 1)" "$(map_reads 3 0)"; do
    under_binder "$map_type $map_type (natural 0)" '' "$map_type" \
        "(and 0 $(inclusion iff 0 3) $altered)" 3 1 $'REFUSED\n'
done
map_case "$(inclusion imp 1 0) $(inclusion imp 0 1) $(map_reads 0 1)" 0 $'PROVEN 0\nCOMPLETE 1\n'
for altered in "$domain_pair" "$(inclusion imp 0 1) $(map_reads 0 1)" \
    "$(inclusion imp 1 0) $(map_reads 0 1)" "$domain_pair $(map_reads 0 2)" \
    "$domain_pair $(map_reads 0 1 3)" "$(inclusion iff 0 2) $(map_reads 0 1)" "$fixed_pair $(map_reads 0 1)"; do
    map_case "$altered" 1 $'REFUSED\n'
done
# A total branch supplies a read only on its own membership guard.
# The two fallback values do not participate in the comparison.
map_arm() {
    printf '(branch 0 %s (at 0 (ref %s) (ref %s) (case_witness %s)) (int_lit %s))' \
        "$(domain_member "${2:-$1}" "${3:-4}")" "$1" "${3:-4}" "${4:-0}" "$1"
}
map_total() { printf '(all 0 (natural 0) (eq 0 %s %s))' "$1" "$2"; }
map_case "$domain_pair $(map_total "$(map_arm 1)" "$(map_arm 0)")" 0 $'PROVEN 0\nCOMPLETE 1\n'
chosen=$(map_total "$(map_arm 0)" "$(map_arm 1)" | sed 's/branch 0/choice 0/g;s/case_witness/guard_witness/g')
map_case "$domain_pair $chosen" 0 $'PROVEN 0\nCOMPLETE 1\n'
map_case "$domain_pair ${chosen/guard_witness 0/guard_witness 1}" 1 $'REFUSED\n'
map_case "$(map_total "$(map_arm 1)" "$(map_arm 0)")" 1 $'REFUSED\n'
for altered in "$(map_arm 0)" "$(map_arm 2)" "$(map_arm 1 0)" "$(map_arm 1 1 3)" "$(map_arm 1 1 4 1)"; do
    map_case "$domain_pair $(map_total "$(map_arm 0)" "$altered")" 1 $'REFUSED\n'
done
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

# SCHEMA-060, CXXTYPE-016. A whole equality of two sequences needs equal sizes
# and equal reads (sequence_check in TypedLawReplay.v), whatever the proven
# goal. `P : @Prop` is slot 1, `s, t, u : seq<T>` are 2 to 4, `n : @N` is 5 and
# `x : T` is 6; the index of a universal premise is 7.
sequences='(sort 0) (prop 0) (seq 0 (rigid 0)) (seq 0 (rigid 0)) (seq 0 (rigid 0)) (natural 0) (rigid 0)'
sizes() { printf '(eq 0 (size 0 (ref %s)) (size 0 (ref %s)))' "$1" "$2"; }
inside() { printf '(lt 0 (ref %s) (size 0 (ref %s)))' "${2:-7}" "$1"; }
at_index() { printf '(at 0 (ref %s) (ref %s) (guard_witness %s))' "$1" "${3:-7}" "$2"; }
everywhere() { printf '(all 0 (natural 0) %s)' "$1"; }
# reads S T INDEX: the reads of S and T at INDEX are equal below both sizes.
reads() {
    printf '(imp 0 (and 0 %s %s) (eq 0 %s %s))' "$(inside "$1" "$3")" "$(inside "$2" "$3")" \
        "$(at_index "$1" 0 "$3")" "$(at_index "$2" 1 "$3")"
}
below() { everywhere "$(reads "$1" "$2" 7)"; }
# arm S BOUND: the read of S as an arm under the bound of BOUND, S itself by default.
arm() { printf '(branch 0 %s (at 0 (ref %s) (ref 7) (case_witness 0)) (ref 6))' "$(inside "${2:-$1}")" "$1"; }
sequent() { check "$(document "$identity" "$trivial" "$(direct "$1" "$2" "$3")")" "${@:4}"; }
whole() { sequent "$sequences" "$1" "${2:-"(eq 0 (ref 2) (ref 3))"}" 0 $'PROVEN 0\nCOMPLETE 1\n'; }
unproven() { sequent "$sequences" "$1" "${2:-"(eq 0 (ref 2) (ref 3))"}" 1 $'REFUSED\n'; }
whole "$(sizes 2 3) $(below 2 3)"
whole "$(sizes 3 2) (named 0 $(below 2 3))" '(eq 0 (ref 3) (ref 2))'
whole "(and 0 $(below 3 2) $(sizes 2 3))"
whole "$(sizes 2 3) $(everywhere "(imp 0 (and 0 $(inside 3) $(inside 2)) (eq 0 $(at_index 2 1) $(at_index 3 0)))")"
whole "$(sizes 2 3) $(everywhere "(and 0 (eq 0 (ref 6) (ref 6)) (imp 0 (and 0 $(inside 2) $(inside 3)) (eq 0 $(at_index 2 1) $(at_index 3 2))))")"
whole "$(sizes 2 3) $(everywhere "(eq 0 $(arm 2) $(arm 3))")"
# The sizes through a natural, and through an equation of sequences.
whole "(eq 0 (size 0 (ref 2)) (ref 5)) (eq 0 (ref 5) (size 0 (ref 3))) $(below 2 3)"
whole "(eq 0 (ref 2) (ref 4)) $(sizes 4 3) $(below 2 3)"
whole "$(sizes 4 3) $(below 4 3) (eq 0 (ref 4) (ref 2))" '(eq 0 (ref 4) (ref 3))'
# Two sequences of one sized type have equal sizes.
vectors='(sort 0) (natural 0) (sized 0 (rigid 0) (ref 1)) (sized 0 (rigid 0) (ref 1))'
sequent "$vectors" "$(everywhere "$(reads 2 3 4)")" '(heq 0 (ref 2) (ref 3))' 0 $'PROVEN 0\nCOMPLETE 1\n'
sequent "$vectors" '(top 0)' '(heq 0 (ref 2) (ref 3))' 1 $'REFUSED\n'
# Equal reads are vacuous at length zero only. The literal must be
# connected to both sizes, including when a type supplies the size.
empty_left='(eq 0 (size 0 (ref 2)) (nat_lit 0))'
whole "$empty_left (eq 0 (nat_lit 0) (size 0 (ref 3)))"
whole "$empty_left (eq 0 (ref 5) (size 0 (ref 2))) (eq 0 (ref 5) (size 0 (ref 3)))"
sequent "$vectors" '(eq 0 (ref 1) (nat_lit 0))' '(heq 0 (ref 2) (ref 3))' 0 $'PROVEN 0\nCOMPLETE 1\n'
unproven "$empty_left"
unproven '(eq 0 (size 0 (ref 3)) (nat_lit 0))'
unproven "$empty_left $(sizes 2 4)"
unproven "$(sizes 2 3) (eq 0 (size 0 (ref 2)) (nat_lit 1))"
sequent "$vectors" '(eq 0 (ref 1) (nat_lit 1))' '(heq 0 (ref 2) (ref 3))' 1 $'REFUSED\n'
# Equal reads alone, equal sizes alone, either of them for another sequence.
unproven "$(below 2 3)"
unproven "$(sizes 2 3)"
unproven "$(everywhere "(eq 0 $(arm 2) $(arm 3))")"
unproven "$(sizes 2 4) $(below 2 3)"
unproven "$(sizes 2 3) $(below 2 4)"
unproven "$(sizes 2 3) $(below 2 2)"
unproven "$(sizes 2 3) $(below 2 3)" '(eq 0 (ref 2) (ref 4))'
# Equal reads at one index, under a further condition, in the other arms or
# under the bound of another sequence.
unproven "$(sizes 2 3) $(everywhere "$(reads 2 3 5)")"
unproven "$(sizes 2 3) $(everywhere "(imp 0 (and 0 (and 0 $(inside 2) $(inside 3)) (ref 1)) (eq 0 $(at_index 2 0) $(at_index 3 1)))")"
unproven "$(sizes 2 3) $(everywhere "(or 0 (ref 1) $(everywhere '(top 0)'))")"
unproven "$(sizes 2 3) $(everywhere "(eq 0 $(arm 2) (branch 0 $(inside 3) (ref 6) (ref 6)))")"
unproven "$(sizes 2 3) $(everywhere "(eq 0 $(arm 2 4) $(arm 3))")"
# Premises that can give equations of elements alone are of no use either.
unproven "$(sizes 2 3) (all 0 (rigid 0) (eq 0 (ref 6) (ref 7)))"
unproven "$(sizes 2 3) (ref 1) (imp 0 (ref 1) (eq 0 (ref 6) (ref 6)))"
# A universal inside another one holds at an instance: at its own index, and
# not at the outer one. Whether the outer type has a value, and what holds of
# a bound sequence, is for the reader.
whole "$(sizes 2 3) $(everywhere "$(everywhere "$(reads 2 3 8)")")"
unproven "$(sizes 2 3) $(everywhere "$(everywhere "$(reads 2 3 7)")")"
whole "$(sizes 2 3) (all 0 (rigid 0) $(everywhere "$(reads 2 3 8)"))"
whole "$(sizes 2 3) (all 0 (seq 0 (rigid 0)) $(everywhere "$(reads 2 7 8)"))"
# A natural always has a witness. Specializing at zero preserves equations
# whose two sides belong to the outer context, including a size chain.
whole "$(everywhere '(eq 0 (ref 2) (ref 3))')"
whole "$(everywhere "$(sizes 2 3)") $(below 2 3)"
whole "$(everywhere "(and 0 $(reads 2 3 7) (eq 0 (size 0 (ref 2)) (ref 5)))") (eq 0 (ref 5) (size 0 (ref 3)))"
# Swapping conjuncts without shifting both witnesses leaves the first
# read pointing at the size equation instead of its bound.
unproven "$(everywhere "(and 0 (eq 0 (size 0 (ref 2)) (ref 5)) $(reads 2 3 7))") (eq 0 (ref 5) (size 0 (ref 3)))"
unproven "$(everywhere '(eq 0 (ref 2) (ref 4))')"
unproven "$(everywhere "$(sizes 2 3)")"
unproven "$(everywhere "$(sizes 2 4)") $(below 2 3)"
unproven "$(everywhere "$(everywhere "$(sizes 2 3)")") $(below 2 4)"
# A supplied proposition can discharge a guard. It may occur later or
# inside a named conjunction. Never project a guard out of an implication.
whole '(imp 0 (ref 1) (eq 0 (ref 2) (ref 3))) (ref 1)'
whole "(named 0 (and 0 (top 0) (ref 1))) (imp 0 (ref 1) $(sizes 2 3)) $(below 2 3)"
# The proposition occupies witness slot 0 inside the implication.
guarded_reads() {
    everywhere "(imp 0 (and 0 $(inside 2) $(inside "$1")) (eq 0 $(at_index 2 1) $(at_index "$1" 2)))"
}
whole "(imp 0 (ref 1) $(guarded_reads 3)) $(sizes 2 3) (ref 1)"
unproven "(imp 0 (ref 1) $(below 2 3)) $(sizes 2 3) (ref 1)"
unproven '(imp 0 (ref 1) (eq 0 (ref 2) (ref 4))) (ref 1)'
unproven "(named 0 (and 0 (top 0) (ref 1))) (imp 0 (ref 1) $(sizes 2 4)) $(below 2 3)"
unproven "(imp 0 (ref 1) $(below 2 4)) $(sizes 2 3) (ref 1)"
unproven "(imp 0 (ref 1) $(guarded_reads 4)) $(sizes 2 3) (ref 1)"
unproven '(imp 0 (ref 1) (eq 0 (ref 2) (ref 3)))'
unproven '(imp 0 (ref 1) (eq 0 (ref 2) (ref 3))) (imp 0 (ref 1) (ref 1))'
guarded_sequences="$sequences (prop 0) (prop 0)"
chain='(imp 0 (ref 8) (eq 0 (ref 2) (ref 3))) (imp 0 (ref 7) (ref 8)) (imp 0 (ref 1) (ref 7))'
sequent "$guarded_sequences" "$chain (ref 1)" '(eq 0 (ref 2) (ref 3))' 0 $'PROVEN 0\nCOMPLETE 1\n'
sequent "$guarded_sequences" "$chain (imp 0 (ref 8) (ref 1))" '(eq 0 (ref 2) (ref 3))' 1 $'REFUSED\n'
# A contradiction, a binder with no guaranteed witness or a row that
# two sequences equal can still leave the verdict to the reader.
whole "$(sizes 2 3) $(everywhere '(bottom 0)')"
whole "$(sizes 2 3) $(everywhere '(lt 0 (size 0 (ref 2)) (ref 7))')"
whole '(all 0 (rigid 0) (eq 0 (ref 2) (ref 3)))'
nested='(sort 0) (seq 0 (rigid 0)) (seq 0 (rigid 0)) (seq 0 (seq 0 (rigid 0)))'
equal_rows() { everywhere "(eq 0 (branch 0 $(inside 3 4) (at 0 (ref 3) (ref 4) (case_witness 0)) (ref 1)) (ref $1))"; }
sequent "$nested" "$(equal_rows 1) $(equal_rows 2)" '(eq 0 (ref 1) (ref 2))' 0 $'PROVEN 0\nCOMPLETE 1\n'

# SCHEMA-089, SCHEMA-091. A premise instance and an induction, with the
# steps before them, are decided again by terminal_check in TypedLawReplay.v.
closed='(EImpI PFalse (EHyp 0))'
terminal() { printf 'schema1 (law 0 (context 0 %s) (given 0 %s) %s %s)' "$1" "$2" "$3" "$4"; }
three='(sort 0) (fn 0 (rigid 0) (rigid 0) (prop 0)) (fn 0 (rigid 0) (rigid 0) (rigid 0)) (rigid 0) (rigid 0) (rigid 0) (natural 0)'
r() { printf '(call 1 %s %s)' "$1" "$2"; }
j() { printf '(call 2 %s %s)' "$1" "$2"; }
stated() { printf '(and 0 %s (imp 0 %s %s))' "$(r "$1" "$2")" "$(r "$1" "$3")" "$(r "$(j "$1" "$2")" "$3")"; }
fact="(all 0 (rigid 0) (all 0 (rigid 0) (all 0 (rigid 0) $(stated '(ref 7)' '(ref 8)' '(ref 9)'))))"
x='(ref 3)' y='(ref 4)' z='(ref 5)'
instance() { check "$(document "$truth" "$closed" "$(terminal "$three" "$fact" "$1" "$2")")" "$3" "$4"; }
instance "$(stated "$x" "$y" "$z")" "(instance 0 $x $y $z)" 0 $'PROVEN 0\nCOMPLETE 1\n'
instance "$(stated "$(j "$x" "$y")" "$x" "$z")" "(instance 0 $(j "$x" "$y") $x $z)" 0 $'PROVEN 0\nCOMPLETE 1\n'
instance "(imp 0 $(r "$x" "$x") $(stated "$x" "$y" "$z"))" "(cut 0 (instance 0 $x $y $z) (intro 0))" 0 \
    $'PROVEN 0\nCOMPLETE 1\n'
# Other terms than the goal states, a natural for `T`, more terms than
# binders, and a kernel goal that is not the closed one.
instance "$(stated "$x" "$y" "$z")" "(instance 0 $x $z $y)" 1 $'REFUSED\n'
instance "$(stated "$x" "$y" "$z")" "(instance 0 $x (ref 6) $z)" 1 $'REFUSED\n'
instance "$(stated "$x" "$y" "$z")" "(instance 0 $x $y $z $x)" 1 $'REFUSED\n'
instance "(imp 0 $(r "$x" "$x") $(stated "$x" "$y" "$z"))" "(cut 0 (instance 0 $x $z $y) (intro 0))" 1 $'REFUSED\n'
check "$(document "$identity" "$trivial" "$(terminal "$three" "$fact" "$(stated "$x" "$y" "$z")" "(instance 0 $x $y $z)")")" \
    1 $'REFUSED\n'
p() { printf '(call 0 %s)' "$1"; }
next() { printf '(add 0 %s (nat_lit 1))' "$1"; }
start="$(p '(nat_lit 0)')"
onward="(all 0 (natural 0) (imp 0 $(p '(ref 1)') $(p "$(next '(ref 1)')")))"
every="(all 0 (natural 0) $(p '(ref 1)'))"
induction() { check "$(document "$truth" "$closed" "$(terminal "$1" "$2" "$3" "$4")")" "$5" "$6"; }
induction '(fn 0 (natural 0) (prop 0))' "$start $onward" "$every" '(induction 0)' 0 $'PROVEN 0\nCOMPLETE 1\n'
# The base at one, the converse step, a malformed edge.
induction '(fn 0 (natural 0) (prop 0))' "$(p '(nat_lit 1)') $onward" "$every" '(induction 0)' 1 $'REFUSED\n'
backward="(all 0 (natural 0) (imp 0 $(p "$(next '(ref 1)')") $(p '(ref 1)')))"
induction '(fn 0 (natural 0) (prop 0))' "$start $backward" "$every" '(induction 0)' 1 $'REFUSED\n'
induction '(fn 0 (natural 0) (prop 0))' "$start $onward" "$every" '(induction 1)' 1 $'REFUSED\n'
peano='(data 0 (name_Peano 0) (variant 0 (name_Zero 0)) (variant 1 (name_Next 0)))'
induction "(fn 0 $peano (prop 0))" "$(p "(ctor 0 $peano)") (all 0 $peano (imp 0 $(p '(ref 1)') $(p "(ctor 1 $peano (ref 1))")))" \
    "(all 0 $peano $(p '(ref 1)'))" '(induction 0)' 0 $'PROVEN 0\nCOMPLETE 1\n'
induction "(fn 0 $peano (prop 0))" "$(p "(ctor 0 $peano)") (all 0 $peano (imp 0 $(p '(ref 1)') $(p "(ctor 0 $peano)")))" \
    "(all 0 $peano $(p '(ref 1)'))" '(induction 0)' 1 $'REFUSED\n'
# A premise at a closed term states the written instance: an operation, a
# relation and a successor of closed terms are read by their operands.
closed_instance() { check "$(document "$truth" "$closed" "$(terminal "$1" "$2" "$3" "(instance 0 $4)")")" "$5" "$6"; }
image='(fn 0 (natural 0) (prop 0)) (fn 0 (natural 0) (natural 0))'
above() { printf '(imp 0 (le 0 (nat_lit 1) %s) %s)' "$(next "$1")" "$(p "$(next "(call 1 $1)")")"; }
closed_instance "$image" "(all 0 (natural 0) $(above '(ref 2)'))" "$(above '(nat_lit 0)')" '(nat_lit 0)' 0 $'PROVEN 0\nCOMPLETE 1\n'
closed_instance "$image" "(all 0 (natural 0) $(above '(ref 2)'))" "$(above '(nat_lit 1)')" '(nat_lit 0)' 1 $'REFUSED\n'
closed_instance "$image" "(all 0 (natural 0) $(above '(ref 2)'))" \
    "(imp 0 (le 0 (nat_lit 1) (nat_lit 1)) $(p "$(next '(call 1 (nat_lit 0))')"))" '(nat_lit 0)' 1 $'REFUSED\n'
successors="(all 0 $peano $(p "(ctor 1 $peano (ref 1))"))"
closed_instance "(fn 0 $peano (prop 0))" "$successors" "$(p "(ctor 1 $peano (ctor 0 $peano))")" "(ctor 0 $peano)" \
    0 $'PROVEN 0\nCOMPLETE 1\n'
closed_instance "(fn 0 $peano (prop 0))" "$successors" "$(p "(ctor 0 $peano)")" "(ctor 0 $peano)" 1 $'REFUSED\n'
# An enumeration has no successor.
bits='(data 0 (name_Bit 0) (variant 0 (name_Low 0)) (variant 0 (name_High 0)))'
induction "(fn 0 $bits (prop 0))" "$(p "(ctor 0 $bits)")" "(all 0 $bits $(p '(ref 1)'))" '(induction 0)' 1 $'REFUSED\n'
# COLLTERM-004. The reader computes an observation of a collection term, so an
# edge that needs one is left to the reader alone.
nothing='(sequence_of 0 (integer 0))'
check "$(document "$truth" "$closed" "$(terminal '(fn 0 (natural 0) (prop 0))' "(all 0 (natural 0) $(p '(ref 1)'))" \
    "$(p "(size 0 $nothing)")" '(instance 0 (nat_lit 0))')")" 0 $'PROVEN 0\nCOMPLETE 1\n'
check "$(document "$truth" "$closed" "$(terminal '(fn 0 (natural 0) (prop 0))' "(all 0 (natural 0) $(p '(ref 1)'))" \
    "$(p '(nat_lit 1)')" '(instance 0 (nat_lit 0))')")" 1 $'REFUSED\n'

# SCHEMA-086 to SCHEMA-088. A Law over a quotient is decided again by
# quotient_check in TypedLawReplay.v: earlier claims state that the relation
# is an equivalence and that each lift the Law uses respects it, and a
# value of the quotient is observed by nothing but its lifts and equality.
entry() {
    local kind=typed: goal=$identity proof=$trivial
    # A numeric reading and a scalar certificate have goals without atoms.
    if [[ $2 != '(law '* ]]; then kind=typed:scalar: goal=$truth proof=$closed; fi
    printf ' (ReplayObligation %s (L) %s (Some %s) (Schema %s))' \
        "$(hex "$kind$(printf '%064d' "$1")")" "$goal" "$proof" "$(hex "schema1 $2")"
}
documents() {
    local entries='' n=0 s
    for s in "$@"; do entries+=$(entry "$n" "$s"); n=$((n + 1)); done
    printf '(ReplayDocument %s %s (L) (L%s))' "$k" "$c" "$entries"
}
prove() {
    local expect='' i
    for ((i = 0; i < $#; i++)); do expect+="PROVEN $i"$'\n'; done
    check "$(documents "$@")" 0 "${expect}COMPLETE $#"$'\n'
}
refuse() { check "$(documents "$@")" 1 $'REFUSED\n'; }
over() { printf '(law 0 (context 0 %s) (given 0 %s) %s (direct 0)%s)' "$1" "$2" "$3" "$4"; }
rel() { printf '(eq 0 (add 0 (fst 0 (ref %s)) (snd 0 (ref %s))) (add 0 (fst 0 (ref %s)) (snd 0 (ref %s))))' "$1" "$2" "$2" "$1"; }
C='(sigma 0 (integer 0) (integer 0))'
Q="(quotient 0 (name_Diff 0) (context 0) $C $(rel 0 1))"
amount='(definition 0 (name_amount 0) (context 0 (quot 0)) (integer 0) (sub 0 (fst 0 (ref 0)) (snd 0 (ref 0))))'
reflexive=$(over "$C" '' "$(rel 0 0)" '')
symmetric=$(over "$C $C" "$(rel 0 1)" "$(rel 1 0)" '')
transitive=$(over "$C $C $C" "$(rel 0 1) $(rel 1 2)" "$(rel 0 2)" '')
diff=" (definitions 0 $Q)"
swap=$(over '(quot 0) (quot 0)' '(eq 0 (ref 0) (ref 1))' '(eq 0 (ref 1) (ref 0))' "$diff")
prove "$reflexive" "$symmetric" "$transitive" "$swap"
# Without any one equivalence claim, with a claim of another relation, or
# with the claims after the Law.
refuse "$symmetric" "$transitive" "$swap"
refuse "$reflexive" "$transitive" "$swap"
refuse "$reflexive" "$symmetric" "$swap"
refuse "$(over "$C" '' '(eq 0 (fst 0 (ref 0)) (fst 0 (ref 0)))' '')" "$symmetric" "$transitive" "$swap"
refuse "$swap" "$reflexive" "$symmetric" "$transitive"
# The structural and the numeric reading of a typed Law state one proposition:
# a claim counts, and a Law cites it, in either. A scalar certificate
# (SCHEMA-012) is no typed Law, whatever it states.
in_form() { printf '%s' "${2/#"(law "/"($1 "}"; }
prove "$reflexive" "$symmetric" "$transitive" "$(in_form numeric "$swap")"
prove "$(in_form numeric "$reflexive")" "$symmetric" "$(in_form numeric "$transitive")" "$swap"
refuse "$(in_form scalar "$reflexive")" "$symmetric" "$transitive" "$swap"
# A lift is used after its independence claim, which alone may state it
# first; a named premise makes another statement. The claim counts whatever
# the order of the definitions block that states it.
lifted=" (definitions 0 $Q $amount)"
independent=$(over '(quot 0) (quot 0)' '(eq 0 (ref 0) (ref 1))' '(eq 0 (use 1 (ref 0)) (use 1 (ref 1)))' "$lifted")
uses=$(over '(quot 0)' '' '(eq 0 (use 1 (ref 0)) (use 1 (ref 0)))' "$lifted")
prove "$reflexive" "$symmetric" "$transitive" "$independent" "$uses"
refuse "$reflexive" "$symmetric" "$transitive" "$uses"
named=$(over '(quot 0) (quot 0)' '(named 0 (eq 0 (ref 0) (ref 1)))' '(eq 0 (use 1 (ref 0)) (use 1 (ref 1)))' "$lifted")
refuse "$reflexive" "$symmetric" "$transitive" "$named"
one='(definition 0 (name_one 0) (context 0) (integer 0) (int_lit 1))'
moved=" (definitions 0 $one $Q ${amount//quot 0/quot 1})"
prove "$reflexive" "$symmetric" "$transitive" "$independent" "$(over '(quot 1)' '' '(eq 0 (use 2 (ref 0)) (use 0))' "$moved")"
# Observed by a projection, compared with a representative or by `heq`,
# inside another type or a closed term, called as a definition, and the
# reader's own mark written in a certificate, with or without a quotient.
for law in "$(over '(quot 0) (quot 0)' '(eq 0 (ref 0) (ref 1))' '(eq 0 (fst 0 (ref 0)) (fst 0 (ref 1)))' "$diff")" \
    "$(over "(quot 0) $C" '' '(eq 0 (ref 0) (ref 1))' "$diff")" \
    "$(over '(quot 0) (quot 0)' '' '(heq 0 (ref 0) (ref 1))' "$diff")" \
    "$(over '(seq 0 (quot 0))' '' '(top 0)' "$diff")" \
    "$(over '(quot 0)' '' '(eq 0 (size 0 (empty 0 (quot 0))) (nat_lit 0))' "$diff")" \
    "$(over "$C $C" '' '(eq 0 (use 0 (ref 0) (ref 1)) (top 0))' "$diff")" \
    "$(over "$C $C" '' '(quotient_eq 0 (ref 0) (ref 1))' "$diff")" \
    "$(over "$C $C" '' '(quotient_eq 0 (ref 0) (ref 1))' '')"; do
    refuse "$reflexive" "$symmetric" "$transitive" "$law"
done
# COLLTERM-004. A closed collection term is one constant of the Law, which
# needs its claims as any other. A term over a parameter is no constant and
# leaves the Law to the reader.
constant=$(over '(quot 0)' '' "(eq 0 (size 0 $nothing) (nat_lit 0))" "$diff")
prove "$reflexive" "$symmetric" "$transitive" "$constant"
refuse "$symmetric" "$transitive" "$constant"
copies='(sequence_of 0 (integer 0) (segment 0 (ref 1) (lambda 0 (params 0 (natural 0)) (within 0 (lt 0 (ref 2) (ref 1)) (use 1 (ref 0))))))'
prove "$reflexive" "$symmetric" "$transitive" "$independent" \
    "$(over '(quot 0) (natural 0)' '' "(eq 0 (size 0 $copies) (ref 1))" "$lifted")"
# A relation that quantifies: its bound variable follows the slots of each claim.
E='(fn 0 (natural 0) (integer 0))'
pointwise() { printf '(all 0 (natural 0) (eq 0 (call %s (ref %s)) (call %s (ref %s))))' "$1" "$3" "$2" "$3"; }
head='(definition 0 (name_head 0) (context 0 (quot 0)) (integer 0) (call 0 (nat_lit 0)))'
prove "$(over "$E" '' "$(pointwise 0 0 1)" '')" "$(over "$E $E" "$(pointwise 0 1 2)" "$(pointwise 1 0 2)" '')" \
    "$(over "$E $E $E" "$(pointwise 0 1 3) $(pointwise 1 2 3)" "$(pointwise 0 2 3)" '')" \
    "$(over '(quot 0) (quot 0)' '(eq 0 (ref 0) (ref 1))' '(eq 0 (use 1 (ref 0)) (use 1 (ref 1)))' \
        " (definitions 0 (quotient 0 (name_Ext 0) (context 0) $E $(pointwise 0 1 2)) $head)")"
# The place of a value of a quotient is decided in every node, also where the
# reader computes the rest of the Law: no call, match or lambda takes or gives
# one, an equality has two of them or none, no type of a binder names one, and
# a choice of two is one. Each Law restates its premise, so its proof is valid.
equivalence() {
    reflexive=$(over "$1" '' "$("$2" 0 0)" '')
    symmetric=$(over "$1 $1" "$("$2" 0 1)" "$("$2" 1 0)" '')
    transitive=$(over "$1 $1 $1" "$("$2" 0 1) $("$2" 1 2)" "$("$2" 0 2)" '')
}
restated() { over "$1" "(named 0 $2)" "$2" " (definitions 0 $3)"; }
# placed CONTEXT FORMULA PLAIN VALUE DEFINITIONS: the formula has a slot at %s.
# It is proven with the slot PLAIN and refused with VALUE, of the quotient.
placed() {
    prove "$reflexive" "$symmetric" "$transitive" "$(restated "$1" "${2/\%s/$3}" "$5")"
    refuse "$reflexive" "$symmetric" "$transitive" "$(restated "$1" "${2/\%s/$4}" "$5")"
}
flags='(data 0 (name_Light 0) (variant 0 (name_Stop 0)) (variant 0 (name_Go 0)))'
always() { printf '(top 0)'; }
any="(quotient 0 (name_Any 0) (context 0) $flags (top 0))"
matched() { printf '(match 0 (ref %s) (arm 0 (name_Stop 0) %s) (arm 1 (name_Go 0) %s))' "$1" "$2" "$3"; }
shown="(eq 0 $(matched %s '(int_lit 0)' '(int_lit 1)') (int_lit 0))"
equivalence "$flags" always
placed "(quot 0) $flags" "$shown" 1 0 "$any"
placed "$flags $flags (quot 0)" \
    "(eq 0 $(matched 0 '(decide 0 (eq 0 (ref 1) (ref %s)))' '(decide 0 (top 0))') (decide 0 (top 0)))" 0 2 "$any"
refuse "$reflexive" "$symmetric" "$transitive" "$(over '(quot 0)' "${shown/\%s/0}" '(top 0)' " (definitions 0 $any)")"
started() { printf '(eq 0 (call %s (nat_lit 0)) (call %s (nat_lit 0)))' "$1" "$2"; }
equivalence "$E" started
placed "(quot 0) $E $flags" "(eq 0 $(matched 2 '(call %s (nat_lit 1))' '(int_lit 0)') (int_lit 0))" 1 0 \
    "(quotient 0 (name_Start 0) (context 0) $E $(started 0 1))"
W='(seq 0 (integer 0))'
alike() { printf '(eq 0 (size 0 (ref %s)) (size 0 (ref %s)))' "$1" "$2"; }
equivalence "$W" alike
length="(quotient 0 (name_Length 0) (context 0) $W $(alike 0 1))"
counted="(definition 0 (name_count 0) (context 0 $W) (natural 0) (size 0 (ref 0)))"
headed="(definition 0 (name_first 0) (context 0 (fn 0 (natural 0) $W)) (natural 0) (size 0 (call 0 (nat_lit 0))))"
some() { printf '(lt 0 (nat_lit 0) (use 1 %s))' "$1"; }
placed "$flags $W (quot 0)" "$(some "$(matched 0 '(ref 1)' '(ref %s)')")" 1 2 "$length $counted"
stepped=$(some '(match 0 (ref 0) (arm 0 (name_Zero 0) (ref 1)) (step 1 (name_Next 0) (ref %s)))')
placed "$peano $W (quot 0)" "$stepped" 1 2 "$length $counted"
placed "$peano $W" "(all 0 (quot 0) $stepped)" 1 2 "$length $counted"
placed "$W (quot 0)" "$(some '(lambda 0 (params 0 (natural 0)) (ref %s))')" 0 1 "$length $headed"
placed "$W (quot 0)" '(all 0 (fin 0 (size 0 (ref %s))) (lt 0 (value 0 (ref 2)) (nat_lit 9)))' 0 1 "$length"
linked='(subtype 0 (natural 0) (eq 0 (ref 0) (ref 1)))'
prove "$reflexive" "$symmetric" "$transitive" "$(restated "$W $W $linked (quot 0)" '(eq 0 (ref 3) (ref 3))' "$length")"
refuse "$reflexive" "$symmetric" "$transitive" "$(restated "(quot 0) (quot 0) $linked" '(eq 0 (ref 0) (ref 0))' "$length")"
count_of="${counted/"$W"/(quot 0)}"
respects=$(over '(quot 0) (quot 0)' '(eq 0 (ref 0) (ref 1))' '(eq 0 (use 1 (ref 0)) (use 1 (ref 1)))' \
    " (definitions 0 $length $count_of)")
either() { some "(choice 0 (lt 0 (nat_lit 0) (ref 3)) (ref 0) (ref $1))"; }
between() { refuse "$reflexive" "$symmetric" "$transitive" "$respects" "$(restated "$1" "$2" "$length $3")"; }
prove "$reflexive" "$symmetric" "$transitive" "$respects" \
    "$(restated "(quot 0) (quot 0) $W (natural 0)" "$(either 1)" "$length $count_of")"
between "(quot 0) (quot 0) $W (natural 0)" "$(either 2)" "$count_of"
between "(quot 0) (quot 0) $W (natural 0)" "$(either 1)" "$counted"
echo "typed replay boundary: $count cases"
