#!/usr/bin/env bash
# Private wire decoder and its CLI: no accepted prefix on an invalid batch;
# distinguish logical refusal (1) from malformed/failed execution (2).
set -euo pipefail
[[ $# == 3 ]] || exit 2
root=$1 checker=$2 work=$3
mkdir -p "$work"
kernel=$(sed -n 's/.*kKernelVersion = "\([^"]*\)".*/\1/p' "$root/kernel/include/cppl/kernel/version.hpp")
core=$(sed -n 's/.*kFormalCoreVersion = "\([^"]*\)".*/\1/p' "$root/kernel/include/cppl/kernel/version.hpp")
hex() { printf 'x'; printf '%s' "$1" | od -An -v -tx1 | tr -d ' \n'; }
k=$(hex "$kernel"); c=$(hex "$core")
empty="(ReplayDocument $k $c (L) (L))"
truep='(PEq (TInt 8 false) (Lit 8 false 1) (Lit 8 false 1))'
proof="(ReplayDocument $k $c (L) (L (ReplayObligation x (L) $truep (Some ERefl))))"
refused="(ReplayDocument x $c (L) (L))"
count=0
check() {
    local value=$1 expected_status=$2 expected=$3 status=0
    printf '%s\n' "$value" > "$work/case.wire"
    "$checker" "${4:---test-cases}" "$work/case.wire" > "$work/case.actual" 2> "$work/case.err" || status=$?
    printf '%s' "$expected" > "$work/case.expected"
    if [[ $status != "$expected_status" ]] || ! cmp -s "$work/case.expected" "$work/case.actual"; then
        echo "wire case $count expected $expected_status, got $status: $value" >&2
        cat "$work/case.actual" "$work/case.err" >&2; exit 1
    fi
    count=$((count+1))
}
check "$empty" 0 $'COMPLETE 0\n'
check "$proof" 0 $'PROVEN 0\nCOMPLETE 1\n'
# The Linux checker is also invoked without replay.sh. An ordinary
# soft limit can be raised, but a smaller hard limit must stay in force.
if [[ $(uname -s) == Linux ]]; then
    printf '%s\n' "$proof" > "$work/stack.wire"
    (ulimit -Ss 8192 && exec "$checker" "$work/stack.wire") > "$work/stack.actual"
    printf 'PROVEN 0\nCOMPLETE 1\n' > "$work/stack.expected"
    cmp "$work/stack.expected" "$work/stack.actual"
    status=0
    (ulimit -Ss 8192 && ulimit -Hs 8192 && exec "$checker" "$work/stack.wire") \
        > "$work/stack.actual" 2> "$work/stack.err" || status=$?
    [[ $status == 2 && ! -s "$work/stack.actual" ]]
    grep -Fq 'insufficient stack for extracted replay' "$work/stack.err"
    count=$((count+2))
fi
# SCHEMA-004,067. Keep the same valid kernel proof of the identity while
# changing only its declaration. No native emitter runs in these checks.
token="(TValue $(hex cppl:typed-law-atom) (L))"
atom="(PEq $token (Var 1) (Var 0))"
goal="(PAll $token (PAll $token (PImp $atom $atom)))"
identity="(EAllI $token (EAllI $token (EImpI $atom (EHyp 0))))"
typed="(ReplayDocument $k $c (L) (L (ReplayObligation $(hex "typed:$(printf '%064d' 0)") (L) $goal (Some $identity)"
pure='schema1 (law 0 (context 0 (prop 0) (prop 0)) (given 0) (imp 0 (ref 0) (ref 0)) (direct 0))'
aligned="$typed (Schema $(hex "$pure")))))"
check "$aligned" 0 $'PROVEN 0\nCOMPLETE 1\n'
check "$typed)))" 2 ''
check "$typed (Schema $(hex "${pure/(ref 0)/(ref 1)}")))))" 1 $'REFUSED\n'
check "$typed (Schema $(hex "${pure//(ref 0)/(ref 2)}")))))" 1 $'REFUSED\n'
check "$typed (Schema $(hex "${pure/(imp 0/(and 0}")))))" 1 $'REFUSED\n'
check "$typed (Schema $(hex "${pure/(given 0)/(given 0 (ref 0))}")))))" 1 $'REFUSED\n'
check "${aligned//(Var 0)/(Var 1)}" 1 $'REFUSED\n'
check "${aligned//(Var 1)/(Var 0)}" 1 $'REFUSED\n'
check "${aligned//(Var 1)/(Var 2)}" 1 $'REFUSED\n'
check "${aligned//$token/(TInt 8 false)}" 1 $'REFUSED\n'
other="$typed (Schema $(hex "${pure//(ref 0)/(ref 1)}")))))"
check "$other" 0 $'PROVEN 0\nCOMPLETE 1\n'
asymmetric="${typed/"(PImp $atom $atom)"/"(PImp $atom (PImp PFalse PFalse))"}"
asymmetric="${asymmetric/"(EHyp 0)"/"(EImpI PFalse (EHyp 0))"}"
forward="${pure/"(imp 0 (ref 0) (ref 0))"/"(imp 0 (ref 0) (top 0))"}"
check "$asymmetric (Schema $(hex "$forward")))))" 0 $'PROVEN 0\nCOMPLETE 1\n'
check "$asymmetric (Schema $(hex "${forward/"(ref 0) (top 0)"/"(top 0) (ref 0)"}")))))" 1 $'REFUSED\n'
check "(ReplayInventoryDocument $other $aligned)" 1 $'REFUSED\n' --inventory
# The application proof establishes only the instantiated prerequisites.
# Even with none, require the prior declaration, arguments and exact result.
digest=$(printf '%064d' 0)
target=$(hex "typed:$(printf '%064d' 1)")
truth='(PImp PFalse PFalse)'
trivial='(EImpI PFalse (EHyp 0))'
edge="(forall_elim 0 (d$digest 0) (ref 1) (ref 0))"
use="${pure//(ref 0)/(ref 1)}"
use="${use/"(direct 0)"/"$edge"}"
apply="${aligned%??} (ReplayObligation $target (L) $truth (Some $trivial)"
check "$apply (Schema $(hex "$use")))))" 0 $'PROVEN 0\nPROVEN 1\nCOMPLETE 2\n'
check "$apply (Schema $(hex "${use/"(ref 1) (ref 0)"/"(ref 0) (ref 1)"}")))))" 1 $'REFUSED\n'
check "$apply (Schema $(hex "${use/"(ref 1) (ref 0)"/"(ref 1)"}")))))" 1 $'REFUSED\n'
check "$apply (Schema $(hex "${use/"(ref 1) (ref 0)"/"(ref 1) (ref 2)"}")))))" 1 $'REFUSED\n'
check "$apply (Schema $(hex "${use/forall_elim 0/forall_elim 1}")))))" 1 $'REFUSED\n'
check "$apply (Schema $(hex "${use/d$digest/d$(printf '%064d' 2)}")))))" 1 $'REFUSED\n'
prior='schema1 (law 0 (context 0 (prop 0)) (given 0 (ref 0)) (ref 0) (direct 0))'
special="schema1 (law 0 (context 0) (given 0) (top 0) (forall_elim 0 (d$digest 0) (top 0)))"
prefix="$typed (Schema $(hex "$prior"))) (ReplayObligation $target (L)"
check "$prefix (PAnd $truth $truth) (Some (EAndI $trivial $trivial)) (Schema $(hex "$special")))))" 0 $'PROVEN 0\nPROVEN 1\nCOMPLETE 2\n'
check "$prefix $truth (Some $trivial) (Schema $(hex "$special")))))" 1 $'REFUSED\n'
# SCHEMA-029,067. The same proof of P -> P cannot justify changing
# a coordinate, using a second head or calling outside the signature.
signature='(fn 0 (rigid 0) (rigid 0) (rigid 1))'
ctx="(context 0 (sort 0) (sort 0) $signature (rigid 0) (rigid 0) (rigid 0))"
given='(given 0 (eq 0 (ref 3) (ref 4)))'
lhs='(call 2 (ref 3) (ref 5))'
rhs='(call 2 (ref 4) (ref 5))'
claim="schema1 (law 0 $ctx $given (eq 0 $lhs $rhs) (direct 0))"
direct="$typed (Schema $(hex "$claim")))))"
check "$direct" 0 $'PROVEN 0\nCOMPLETE 1\n'
check "$typed (Schema $(hex "${claim/"$rhs"/"(call 2 (ref 4) (ref 3))"}")))))" 1 $'REFUSED\n'
check "$typed (Schema $(hex "${claim/"$lhs"/"(call 2 (ref 5) (ref 5))"}")))))" 1 $'REFUSED\n'
check "$typed (Schema $(hex "${claim/"$rhs"/"(call 2 (ref 4))"}")))))" 1 $'REFUSED\n'
check "$typed (Schema $(hex "${claim/"$rhs"/"$lhs"}")))))" 1 $'REFUSED\n'
check "$typed (Schema $(hex "${claim//"(ref 5)"/"(ref 6)"}")))))" 1 $'REFUSED\n'
check "$typed (Schema $(hex "${claim/"$signature"/"(fn 0 (rigid 0) (rigid 1) (rigid 1))"}")))))" 1 $'REFUSED\n'
check "$typed (Schema $(hex "${claim/"$signature"/"(fn 0 (rigid 0) (rigid 0) (rigid 3))"}")))))" 1 $'REFUSED\n'
check "$typed (Schema $(hex "${claim/"(sort 0)"/"(sort 256)"}")))))" 1 $'REFUSED\n'
check "$typed (Schema $(hex "${claim/"$given"/"(given 0 (eq 0 (ref 4) (ref 3)))"}")))))" 0 $'PROVEN 0\nCOMPLETE 1\n'
check "$typed (Schema $(hex "${claim/"$given"/"(given 0 (eq 0 (ref 3) (ref 5)))"}")))))" 1 $'REFUSED\n'
two_heads="${claim/"$ctx"/"${ctx%?} $signature)"}"
two_heads="${two_heads/"$rhs"/"(call 6 (ref 4) (ref 5))"}"
check "$typed (Schema $(hex "$two_heads")))))" 1 $'REFUSED\n'
# The first coordinate is reflexive. Its proof remains in the left fold.
conjoined="${typed/"(PImp $atom $atom)"/"(PImp $atom (PAnd $truth $atom))"}"
conjoined="${conjoined/"(EHyp 0)"/"(EAndI $trivial (EHyp 0))"}"
last="${claim/"$lhs $rhs"/"(call 2 (ref 5) (ref 3)) (call 2 (ref 5) (ref 4))"}"
check "$conjoined (Schema $(hex "$last")))))" 0 $'PROVEN 0\nCOMPLETE 1\n'
check "$typed (Schema $(hex "$last")))))" 1 $'REFUSED\n'
# An application proves the caller's conjunction. The declaration, its
# implicit sort map and the substituted result are checked separately.
actuals='(ref 2) (ref 4) (ref 5) (ref 3)'
instance="schema1 (law 0 $ctx (given 0 (eq 0 (ref 4) (ref 5))) (eq 0 (call 2 (ref 4) (ref 3)) (call 2 (ref 5) (ref 3))) (forall_elim 0 (d$digest 0) $actuals))"
requirement="(PAll $token (PAll $token (PImp $atom (PAnd $truth $atom))))"
prerequisite="(EAllI $token (EAllI $token (EImpI $atom (EAndI $trivial (EHyp 0)))))"
second="${direct%??} (ReplayObligation $target (L) $requirement (Some $prerequisite)"
check "$second (Schema $(hex "$instance")))))" 0 $'PROVEN 0\nPROVEN 1\nCOMPLETE 2\n'
check "$second (Schema $(hex "${instance/"$actuals"/"(ref 0) (ref 1) $actuals"}")))))" 0 $'PROVEN 0\nPROVEN 1\nCOMPLETE 2\n'
check "$second (Schema $(hex "${instance/"$actuals"/"(ref 1) (ref 0) $actuals"}")))))" 1 $'REFUSED\n'
check "$second (Schema $(hex "${instance/"$actuals"/"(ref 2) (ref 5) (ref 4) (ref 3)"}")))))" 1 $'REFUSED\n'
check "$second (Schema $(hex "${instance/"$actuals"/"(ref 2) (ref 4) (ref 5)"}")))))" 1 $'REFUSED\n'
check "$second (Schema $(hex "${instance/"$actuals"/"(ref 2) (ref 4) (ref 5) (ref 4)"}")))))" 1 $'REFUSED\n'
check "$second (Schema $(hex "${instance/"(sort 0)"/"(sort 1)"}")))))" 1 $'REFUSED\n'
check "$second (Schema $(hex "${instance/"(ref 4) (ref 5)"/"(ref 3) (ref 5)"}")))))" 1 $'REFUSED\n'
check "$second (Schema $(hex "${instance/forall_elim 0/forall_elim 1}")))))" 1 $'REFUSED\n'
check "$second (Schema $(hex "${instance/d$digest/d$(printf '%064d' 3)}")))))" 1 $'REFUSED\n'
check "$typed (Schema $(hex "${claim/"(ref 5)"/"(ref 5 (ref 3))"}")))))" 2 ''
check "$typed (Schema $(hex "${claim/"(rigid 0)"/"(rigid 0 (rigid 0))"}")))))" 2 ''
check "$typed (Schema $(hex "${claim/"(fn 0"/"(fn 1"}")))))" 2 ''
check "${aligned%??} (ReplayObligation $target (L) $requirement (Some $prerequisite) (Schema $(hex "$instance")))))" 1 $'REFUSED\n'
check "${direct%??} (ReplayObligation $target (L) $truth (Some $trivial) (Schema $(hex "$use")))))" 1 $'REFUSED\n'
# SCHEMA-029,067. One path goes from x to z and the other from z to x.
# Copying the first path would still give a valid abstract kernel proof.
path_atom="${atom/(Var 1)/(Var 2)}"
xy='(eq 0 (ref 3) (ref 4))'
zy='(eq 0 (ref 5) (ref 4))'
paths="schema1 (law 0 $ctx (given 0 $xy $zy) (eq 0 $lhs (call 2 (ref 5) (ref 3))) (direct 0))"
outward="(PAnd $atom $path_atom)"
inward="(PAnd $path_atom $atom)"
out_proof='(EAndI (EHyp 1) (EHyp 0))'
in_proof='(EAndI (EHyp 0) (EHyp 1))'
path_goal="(PAll $token (PAll $token (PAll $token (PImp $atom (PImp $path_atom (PAnd $outward $inward))))))"
path_proof="(EAllI $token (EAllI $token (EAllI $token (EImpI $atom (EImpI $path_atom (EAndI $out_proof $in_proof))))))"
path_doc="${typed/"$goal"/"$path_goal"}"
path_doc="${path_doc/"$identity"/"$path_proof"}"
path_prefix="$path_doc (Schema $(hex "$paths"))"
check "$path_prefix)))" 0 $'PROVEN 0\nCOMPLETE 1\n'
duplicate="${path_prefix/"$inward"/"$outward"}"
check "${duplicate/"$in_proof"/"$out_proof"})))" 1 $'REFUSED\n'
check "$path_doc (Schema $(hex "${paths/"$xy $zy"/"$zy $xy"}")))))" 1 $'REFUSED\n'
check "$path_doc (Schema $(hex "${paths/"$zy"/"$xy"}")))))" 1 $'REFUSED\n'
check "$path_doc (Schema $(hex "${paths/"$zy"/"(eq 0 (ref 5) (ref 6))"}")))))" 1 $'REFUSED\n'
check "$path_doc (Schema $(hex "${paths/"$zy"/"(eq 0 (ref 4) (ref 5))"}")))))" 0 $'PROVEN 0\nCOMPLETE 1\n'
check "$typed (Schema $(hex "${claim/"$given"/"(given 0)"}")))))" 1 $'REFUSED\n'
reflexive="schema1 (law 0 $ctx (given 0) (eq 0 $lhs $lhs) (direct 0))"
unconditional="(ReplayDocument $k $c (L) (L (ReplayObligation $target (L) $truth (Some $trivial)"
check "$unconditional (Schema $(hex "$reflexive")))))" 0 $'PROVEN 0\nCOMPLETE 1\n'
check "$unconditional (Schema $(hex "${reflexive/"$lhs"/"$rhs"}")))))" 1 $'REFUSED\n'
ordered='(ref 2) (ref 3) (ref 4) (ref 5)'
specialized="${paths/"(direct 0)"/"(forall_elim 0 (d$digest 0) $ordered)"}"
path_required="${path_goal/"(PAnd $outward $inward)"/"(PAnd (PAnd $truth $atom) $path_atom)"}"
path_checked="${path_proof/"(EAndI $out_proof $in_proof)"/"(EAndI (EAndI $trivial (EHyp 1)) (EHyp 0))"}"
next_path="$path_prefix) (ReplayObligation $target (L) $path_required (Some $path_checked)"
check "$next_path (Schema $(hex "$specialized")))))" 0 $'PROVEN 0\nPROVEN 1\nCOMPLETE 2\n'
# The middle slot is absent from the conclusion. Changing it only
# changes the prerequisites, including a new reflexive first slot.
check "$next_path (Schema $(hex "${specialized/"$ordered"/"(ref 2) (ref 3) (ref 3) (ref 5)"}")))))" 1 $'REFUSED\n'
check "$next_path (Schema $(hex "${specialized/"$ordered"/"(ref 2) (ref 5) (ref 4) (ref 3)"}")))))" 1 $'REFUSED\n'
check "$next_path (Schema $(hex "${specialized/forall_elim 0/forall_elim 1}")))))" 1 $'REFUSED\n'
# P is instantiated by the entire equality, not by its first coordinate.
actual_equation="(eq 0 $lhs $rhs)"
as_fact="${claim/"(direct 0)"/"(forall_elim 0 (d$digest 0) $actual_equation)"}"
by_fact="$prefix $requirement (Some $prerequisite)"
check "$by_fact (Schema $(hex "$as_fact")))))" 0 $'PROVEN 0\nPROVEN 1\nCOMPLETE 2\n'
wrong_fact="${as_fact/"(d$digest 0) $actual_equation"/"(d$digest 0) $xy"}"
check "$by_fact (Schema $(hex "$wrong_fact")))))" 1 $'REFUSED\n'
check "$prefix $goal (Some $identity) (Schema $(hex "$as_fact")))))" 1 $'REFUSED\n'
check "$by_fact (Schema $(hex "${as_fact/"(d$digest 0)"/"(d$digest 0) (top 0)"}")))))" 1 $'REFUSED\n'
# A proof of H ==> H && H cannot replace the reverse implication.
relation="(PImp $atom ${atom/(Var 1)/(Var 2)})"
duplicated="(PAll $token (PAll $token (PAll $token (PImp $relation (PAnd $relation $relation)))))"
copy="(EAllI $token (EAllI $token (EAllI $token (EImpI $relation (EAndI (EHyp 0) (EHyp 0))))))"
duplicator="${typed/"$goal"/"$duplicated"}"
duplicator="${duplicator/"$identity"/"$copy"}"
h='(imp 0 (ref 0) (ref 1))'
twice="schema1 (law 0 (context 0 (prop 0) (prop 0)) (given 0 $h) (and 0 $h $h) (direct 0))"
check "$duplicator (Schema $(hex "$twice")))))" 0 $'PROVEN 0\nCOMPLETE 1\n'
check "$duplicator (Schema $(hex "${twice/"(and 0 $h $h)"/"(iff 0 (ref 0) (ref 1))"}")))))" 1 $'REFUSED\n'
check "$duplicator (Schema $(hex "${twice//(ref 1)/(ref 0)}")))))" 1 $'REFUSED\n'
trusted="(ReplayDocument $k $c (L) (L (ReplayObligation x61 (L) PFalse (Assumption x62))))"
check "$trusted" 0 $'TRUSTED 0 "a"\nCOMPLETE 1\n'
check "(ReplayInventoryDocument $trusted $trusted)" 0 $'TRUSTED 0 "a"\nCOMPLETE 1\n' --inventory
check "(ReplayInventoryDocument $trusted ${trusted/Assumption x62/Assumption x63})" 1 $'REFUSED\n' --inventory
check "$refused" 1 $'REFUSED\n'
check "(Batch (L $proof $refused $empty))" 1 $'PROVEN 0\nCOMPLETE 1\nREFUSED\nCOMPLETE 0\n'
# Only the explicitly selected test interface accepts batches or model probes.
for value in "(Batch (L $proof))" '(ExactCertificateCase 0 (L (Constraint (L) 1)) (L) (FarkasSum (L (Pair 0 1))))'; do
    printf '%s\n' "$value" > "$work/test-only.wire"
    status=0
    "$checker" "$work/test-only.wire" > "$work/case.actual" 2> "$work/case.err" || status=$?
    [[ $status == 2 && ! -s "$work/case.actual" ]]
done
for bad in '' '()' '(Batch (L))' '(Batch (L (Batch (L))))' '(Unknown)' ')' '(' \
    "$empty trailing" "$empty $empty" "(Batch (L $proof (Unknown)))" "(Batch (L $proof (ReplayDocument)))" \
    "(ReplayDocument $k $c (L) (L) extra)" "(ReplayDocument $k $c (X) (L))" \
    "(ReplayDocument x0 $c (L) (L))" "(ReplayDocument xgg $c (L) (L))" \
    "(ReplayDocument xFF $c (L) (L))" "(ReplayDocument $k $c (L) (L (ReplayObligation x (L) $truep (Some Unknown))))" \
    "(ReplayDocument $k $c (L) (L (ReplayObligation x (L) $truep (Some (ERefl)))))" \
    "(ReplayDocument $k $c (L) (L (ReplayObligation x61 (L) $truep None)))" \
    "(ReplayDocument $k $c (L) (L (ReplayObligation x (L) $truep (Some (EHyp -1)))))" \
    '(CertificateCase -1 (L) (L) (FarkasSum (L)))' '(CertificateCase 01 (L) (L) (FarkasSum (L)))' \
    '(CertificateCase -0 (L) (L) (FarkasSum (L)))' '(CertificateCase +1 (L) (L) (FarkasSum (L)))' \
    '(CertificateCase 1000000000000000000000000000000000000000 (L) (L) (FarkasSum (L)))' \
    '(CertificateCase 0 (L (Constraint (L) 1)) (L) (FarkasSum (L (Pair 0 1.0))))' \
    '(CertificateCase 0 (L (Constraint (L) 1)) (L) (FarkasSum (L (Pair 0 -))))'; do
    check "$bad" 2 ''
    # A previous well-formed result may not leak on any decode failure.
    # Empty text is excluded because adding it would not change the batch.
    if [[ -n $bad && $bad != "$empty $empty" && $bad != "$empty trailing" ]]; then
        check "(Batch (L $proof $bad))" 2 ''
    fi
done
# Every proper nonempty truncation of the complete small proof document fails
# at the decoder rather than being mistaken for a successful empty document.
for ((i=1; i<${#proof}; ++i)); do check "${proof:0:i}" 2 ''; done
# Exact upper bound for raw parse nesting, and one beyond it, exercised as
# malformed inputs (no model computation needed for these hostile trees).
for depth in 521 1024 4096; do
    printf -v left '%*s' "$depth" ''; left=${left// /\(}; printf -v right '%*s' "$depth" ''; right=${right// /\)}
    check "$left$right" 2 ''
done
for atom_size in 131074 262144; do
    printf -v atom '%*s' "$atom_size" ''; atom=${atom// /a}; check "(ReplayDocument $atom $c (L) (L))" 2 ''
done
# Actual binary payloads rather than a shell string (which cannot hold NUL).
for byte in '\000' '\377' '\011' '\015'; do
    printf '%s' "$empty" > "$work/binary.wire"; printf '%b' "$byte" >> "$work/binary.wire"
    status=0; "$checker" "$work/binary.wire" > "$work/case.actual" 2> "$work/case.err" || status=$?
    [[ $status == 2 && ! -s "$work/case.actual" ]]; count=$((count+1))
done
for mode in no-arg missing-file extra-arg; do
    status=0
    case $mode in
        no-arg) "$checker" > "$work/case.actual" 2> "$work/case.err" || status=$? ;;
        missing-file) "$checker" "$work/absent.wire" > "$work/case.actual" 2> "$work/case.err" || status=$? ;;
        extra-arg) "$checker" "$work/case.wire" extra > "$work/case.actual" 2> "$work/case.err" || status=$? ;;
    esac
    [[ $status == 2 && ! -s "$work/case.actual" ]]; count=$((count+1))
done
printf '%s\n' "$count wire boundary and CLI assertions passed"
