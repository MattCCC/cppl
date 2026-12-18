#!/usr/bin/env bash
# Independent known-answer expectations: neither native nor extracted results
# serve as the oracle for these cases. Go through the PUBLIC evidence format.
set -euo pipefail
[[ $# == 5 ]] || exit 2
root=$1 work=$2 native=$3 emitter=$4 checker=$5
mkdir -p "$work"
export CPPL_NATIVE_RECHECK="$native" CPPL_REPLAY_EMITTER="$emitter" CPPL_REFERENCE_CHECKER="$checker"
compare="$root/tests/formal/compare-evidence.sh"
kernel=$(sed -n 's/.*kKernelVersion = "\([^"]*\)".*/\1/p' "$root/kernel/include/cppl/kernel/version.hpp")
core=$(sed -n 's/.*kFormalCoreVersion = "\([^"]*\)".*/\1/p' "$root/kernel/include/cppl/kernel/version.hpp")
[[ -n $kernel && -n $core ]]
header() { printf '(cppl-evidence 1\n(kernel %d:%s)\n(core %d:%s)\n' "${#kernel}" "$kernel" "${#core}" "$core"; }
obligation() {
    local id=$1 goal=$2 proof=$3 premises=${4:-'(premises)'} subject=${5-t}
    printf '(obligation %d:%s 1:t %d:%s (at 1:t 1 1) 1:t %s %s %s)' \
        "${#id}" "$id" "${#subject}" "$subject" "$goal" "$premises" "$proof"
}
# Run the differential adapter and independently assert the complete ordered
# status stream, plus its exit code. This also catches common-mode defects.
assert_doc() {
    local name=$1 expected_status=$2 status=0
    "$compare" "$work/$name.evidence" > "$work/$name.out" 2> "$work/$name.err" || status=$?
    if [[ $status != "$expected_status" ]]; then
        echo "unexpected status for $name: $status (expected $expected_status)" >&2
        cat "$work/$name.out" "$work/$name.err" >&2; exit 1
    fi
    awk '/^(PROVEN|RELATIVE|TRUSTED|REJECTED) obligation / {print $1, n++} /^cppl-recheck: [0-9]+ proven assumption-free,/ {complete=1} END {if (complete) print "COMPLETE",n+0; else print "REFUSED"}' \
        "$work/$name.out" > "$work/$name.actual"
    diff -u "$work/$name.expected" "$work/$name.actual"
}
start() { header > "$work/$1.evidence"; printf '(definitions%s)\n(obligations' "${2:-}" >> "$work/$1.evidence"; : > "$work/$1.expected"; count=0; rejected=0; }
add() {
    local name=$1 id=$2 verdict=$3 goal=$4 proof=$5 premises=${6:-'(premises)'}
    printf '\n' >> "$work/$name.evidence"
    obligation "$id" "$goal" "$proof" "$premises" "${7-t}" >> "$work/$name.evidence"
    printf '%s %d\n' "$verdict" "$count" >> "$work/$name.expected"
    count=$((count+1)); if [[ $verdict == REJECTED ]]; then rejected=1; fi
}
finish() { printf '))\n' >> "$work/$1.evidence"; printf 'COMPLETE %d\n' "$count" >> "$work/$1.expected"; assert_doc "$1" "$rejected"; }
# Use one true and one false concrete equality and distinguishable true goals.
# All 19 rule constructors have a positive and a negative witness, with the
# same canonical serialization path as compiler-generated proofs. These are
# varied over machine widths and values instead of cloning identical fixtures.
rules=0
for width in 8 16 32 64; do
  t="(int $width u)"; bit='(int 1 u)'; v='(var 0)'; r='(refl)';
  for n in 0 1 2 7 15 31 63 127 254; do
    name="rules-$width-$n"; start "$name"
    a="(lit $width u $n)"; b="(lit $width u $((n+1)))"; z="(lit $width u 0)"
    p="(eq $t $a $a)"; q="(eq $t $b $b)"; f="(eq $t $a $b)"
    body="(eq $t $v $v)"; all="(forall $t $body)"; intro="(forall_intro $t $r)"
    imp="(implies $p $q)"; and="(and $p $q)"; or="(or $p $q)"
    wbody="(eq $t $v $a)"; ex="(exists $t $wbody)"; exi="(exists_intro $t $a $wbody $r)"
    # Reflexivity, quantifiers, hypothesis, implication.
    add "$name" refl-ok PROVEN "$p" "(proof $r)"
    add "$name" refl-bad REJECTED "$f" "(proof $r)"
    add "$name" alli-ok PROVEN "$all" "(proof $intro)"
    add "$name" alli-bad REJECTED "$all" "(proof (forall_intro $bit $r))"
    add "$name" alle-ok PROVEN "$p" "(proof (forall_elim $all $intro $a))"
    add "$name" alle-bad REJECTED "$q" "(proof (forall_elim $all $intro $a))"
    add "$name" hyp-ok PROVEN "(implies $f $f)" "(proof (implies_intro $f (hyp 0)))"
    add "$name" hyp-bad REJECTED "(implies $f $f)" "(proof (implies_intro $f (hyp 1)))"
    add "$name" impi-ok PROVEN "$imp" "(proof (implies_intro $p $r))"
    add "$name" impi-bad REJECTED "$imp" "(proof (implies_intro $f $r))"
    add "$name" impe-ok PROVEN "$q" "(proof (implies_elim $imp (implies_intro $p $r) $r))"
    add "$name" impe-bad REJECTED "$p" "(proof (implies_elim $imp (implies_intro $p $r) $r))"
    # Equality transport and conditional: a constant motive has the same
    # conclusion on both branches. A changed motive or premise must fail.
    add "$name" eqe-ok PROVEN "$p" "(proof (eq_elim $t $a $a $wbody $r $r))"
    add "$name" eqe-bad REJECTED "$p" "(proof (eq_elim $t $a $b $wbody $r $r))"
    c='(lit 1 u 1)'; yes="(eq $bit $c (lit 1 u 1))"; no="(eq $bit $c (lit 1 u 0))"
    add "$name" cond-ok PROVEN "$p" "(proof (cond_elim $t $c $a $b $p (implies_intro $yes $r) (implies_intro $no $r)))"
    add "$name" cond-bad REJECTED "$p" "(proof (cond_elim $t $c $a $b $p (implies_intro $no $r) (implies_intro $yes $r)))"
    # Linear known-answer derived from the existing x<=10 -> x<20 edge case.
    lp='(eq (int 1 u) (prim less_equal 32 u (var 0) (lit 32 u 10)) (lit 1 u 1))'
    lq='(eq (int 1 u) (prim less 32 u (var 0) (lit 32 u 20)) (lit 1 u 1))'
    lg="(forall (int 32 u) (implies $lp $lq))"
    add "$name" lin-ok PROVEN "$lg" "(proof (forall_intro (int 32 u) (implies_intro $lp (linear (farkas (by 2 1) (by 3 1)) (fact $lp (hyp 0))))))"
    add "$name" lin-bad REJECTED "$lg" "(proof (forall_intro (int 32 u) (implies_intro $lp (linear (farkas (by 2 1) (by 3 2)) (fact $lp (hyp 0))))))"
    add "$name" andi-ok PROVEN "$and" "(proof (and_intro $r $r))"
    add "$name" andi-bad REJECTED "(and $p $f)" "(proof (and_intro $r $r))"
    add "$name" ande-ok PROVEN "$p" "(proof (and_elim $and (and_intro $r $r) left))"
    add "$name" ande-bad REJECTED "$p" "(proof (and_elim $and (and_intro $r $r) right))"
    add "$name" ori-ok PROVEN "(or $p $f)" "(proof (or_intro $r left))"
    add "$name" ori-bad REJECTED "(or $p $f)" "(proof (or_intro $r right))"
    add "$name" ore-ok PROVEN "$p" "(proof (or_elim $or (or_intro $r left) (implies_intro $p $r) (implies_intro $q $r)))"
    add "$name" ore-bad REJECTED "$p" "(proof (or_elim $or (or_intro $r left) (implies_intro $q $r) (implies_intro $p $r)))"
    add "$name" falsee-ok PROVEN "(implies (false) $f)" "(proof (implies_intro (false) (false_elim (hyp 0))))"
    add "$name" falsee-bad REJECTED "$f" "(proof (false_elim $r))"
    # Fixed unsigned induction example from the shared edge-table semantics.
    ig='(forall (int 8 u) (eq (int 1 u) (prim less_equal 8 u (lit 8 u 0) (var 0)) (lit 1 u 1)))'
    range='(eq (int 1 u) (prim less 8 u (var 0) (lit 8 u 255)) (lit 1 u 1))'
    inv='(eq (int 1 u) (prim less_equal 8 u (lit 8 u 0) (var 0)) (lit 1 u 1))'
    step="(forall_intro (int 8 u) (implies_intro $range (implies_intro $inv $r)))"
    add "$name" ind-ok PROVEN "$ig" "(proof (induction (int 8 u) $r $step))"
    add "$name" ind-bad REJECTED "$ig" "(proof (induction (int 16 u) $r $step))"
    add "$name" exi-ok PROVEN "$ex" "(proof $exi)"
    add "$name" exi-bad REJECTED "$ex" "(proof (exists_intro $t $b $wbody $r))"
    add "$name" exe-ok PROVEN "$p" "(proof (exists_elim $ex $exi (forall_intro $t (implies_intro $wbody $r))))"
    add "$name" exe-bad REJECTED "$f" "(proof (exists_elim $ex $exi (forall_intro $t (implies_intro $wbody $r))))"
    # Float row 0: exact syntactic commutativity statement, not the native
    # row builder. Integer row 1: the divisor is not -1.
    ft='(float binary32)'; fg="(forall $ft (forall $ft (eq $ft (fprim fadd $ft (var 1) (var 0)) (fprim fadd $ft (var 0) (var 1)))))"
    add "$name" float-ok PROVEN "$fg" "(proof (float_fact 0 $ft))"
    add "$name" float-bad REJECTED "$fg" "(proof (float_fact 1 $ft))"
    it="(int $width s)"; premise="(eq $bit (prim equal $width s (var 0) (lit $width s -1)) (lit 1 u 0))"
    conclusion="(eq $bit (prim mul_fits $width s (prim quotient $width s (var 1) (var 0)) (var 0)) (lit 1 u 1))"
    intg="(forall $it (forall $it (implies $premise $conclusion)))"
    add "$name" int-ok PROVEN "$intg" "(proof (int_fact 1 $it))"
    add "$name" int-bad REJECTED "$intg" "(proof (int_fact 0 $it))"
    [[ $count == 38 ]]; rules=$((rules+count)); finish "$name"
  done
done
# A single document with mixed verdicts in a non-sorted order. Check that the
# checker cannot conflate an explicit assumption with a closed proof.
start mixed
p='(eq (int 8 u) (lit 8 u 1) (lit 8 u 1))'; f='(eq (int 8 u) (lit 8 u 1) (lit 8 u 2))'
add mixed t TRUSTED "$f" '(trusted)'
add mixed p PROVEN "$p" '(proof (refl))'
add mixed r RELATIVE "$f" "(proof (implies_intro $f (hyp 0)))" "(premises (premise 1:x $f))"
add mixed bad REJECTED "$f" '(proof (refl))'
add mixed trust-premise REJECTED "$p" '(trusted)' "(premises (premise 1:x $p))"
add mixed swapped REJECTED "$f" "(proof (implies_intro $f (implies_intro $p (hyp 0))))" "(premises (premise 1:x $f) (premise 1:y $p))"
add mixed ordered RELATIVE "$f" "(proof (implies_intro $f (implies_intro $p (hyp 1))))" "(premises (premise 1:x $f) (premise 1:y $p))"
add mixed p2 PROVEN "$p" '(proof (refl))'
# SPEC: TRUSTED-001, TRUSTED-005. A named, closed false statement can
# remain an assumption. Its identity must still pass the kernel.
add mixed open REJECTED '(eq (int 8 u) (var 0) (var 0))' '(trusted)'
add mixed untyped REJECTED '(eq (int 8 u) (lit 32 u 0) (lit 32 u 0))' '(trusted)'
add mixed unnamed REJECTED "$p" '(trusted)' '(premises)' ''
finish mixed
status=0
sh "$root/tools/formal/replay.sh" "$work/mixed.evidence" "$emitter" "$checker" > "$work/named" || status=$?
[[ $status == 1 ]]
grep -Fxq 'TRUSTED 0 "t"' "$work/named"
grep -Fxq 'RELATIVE 2 "x"' "$work/named"
grep -Fxq 'RELATIVE 6 "x" "y"' "$work/named"

# SPEC: CXXTYPE-014. A large intermediate must be refused even for refl,
# under a conversion and when the outer operation cancels it completely.
start magnitude
outside='(lit 0 s -170141183460469231731687303715884105728)'
add magnitude literal REJECTED "(eq (int 0 s) $outside $outside)" '(proof (refl))'
max=170141183460469231731687303715884105727
for sign in '' '-'; do
    edge="(lit 0 s $sign$max)"
    too_big="(prim mul_wrap 0 s $edge (lit 0 s 2))"
    add magnitude "edge$sign" PROVEN "(eq (int 0 s) $edge $edge)" '(proof (refl))'
    add magnitude "mul$sign" REJECTED "(eq (int 0 s) $too_big $too_big)" '(proof (refl))'
    add magnitude "cancel$sign" REJECTED "(eq (int 0 s) (prim sub_wrap 0 s $too_big $too_big) (lit 0 s 0))" '(proof (refl))'
    add magnitude "cast$sign" REJECTED "(eq (int 8 u) (prim convert 8 u $too_big) (prim convert 8 u $too_big))" '(proof (refl))'
done
finish magnitude
start bad-definition $'\n'"(define 0 1:a (params) (int 0 s) $outside)"
printf '))\n' >> "$work/bad-definition.evidence"
echo REFUSED > "$work/bad-definition.expected"
assert_doc bad-definition 1
start empty; finish empty
# Definition admission: valid dependency DAG, reordering, missing or duplicate
# ids, self calls, cycles, wrong type, parameter order and out-of-scope binder.
d0='(define 0 1:a (params (int 8 u)) (int 8 u) (var 0))'
d1='(define 1 1:b (params (int 8 u)) (int 8 u) (call 0 (var 0)))'
start defs-ok $'\n'"$d0"$'\n'"$d1"
add defs-ok call PROVEN '(eq (int 8 u) (call 1 (lit 8 u 23)) (lit 8 u 23))' '(proof (refl))'
finish defs-ok
for defs in "$d1|$d0" "$d0|$d0" "$d1" \
  '(define 0 1:a (params (int 8 u)) (int 8 u) (call 0 (var 0)))' \
  '(define 0 1:a (params (int 8 u)) (int 8 u) (var 1))' \
  '(define 0 1:a (params (int 8 u)) (int 16 u) (var 0))' \
  '(define 0 1:a (params (int 8 u) (int 16 u)) (int 8 u) (var 0))'; do
    { header; printf '(definitions\n%s)\n(obligations))\n' "${defs//|/$'\n'}"; } > "$work/defs-bad.evidence"
    echo REFUSED > "$work/defs-bad.expected"; assert_doc defs-bad 1
done
printf '%s\n' "$rules known-answer rule obligations, 8 mixed-trust obligations, empty evidence and definition admission cases passed"

# Replay all independently specified floating-point bit-pattern rows from the
# existing table through canonical evidence, the C++ wire emitter and extracted
# checker. Every evaluation also has a wrong-result mutation. No host FP.
hexdec() { printf '%u' "$1"; }
int_type() {
    case $1 in z) printf '(int 0 s)' ;; i*) printf '(int %s s)' "${1#i}" ;; u*) printf '(int %s u)' "${1#u}" ;; *) exit 2 ;; esac
}
int_lit() {
    local t=$1 val=$2
    case $t in z) printf '(lit 0 s %s)' "$val" ;; i*) printf '(lit %s s %s)' "${t#i}" "$val" ;; u*) printf '(lit %s u %s)' "${t#u}" "$val" ;; *) exit 2 ;; esac
}
float_rows=0; start float-edges
while IFS=$'\t' read -r label op format a b result extra; do
    [[ -n $label && $label != \#* ]] || continue
    [[ -z $extra && -n $result ]]
    ft="(float $format)"
    if [[ $op == fof_int ]]; then at=$(int_lit "${a%%:*}" "${a#*:}"); else at="(flit $format $(hexdec "$a"))"; fi
    case $op in
        canonical)
            if [[ $result == 1 ]]; then verdict=PROVEN; else [[ $result == 0 ]]; verdict=REJECTED; fi
            add float-edges "$label" "$verdict" "(eq $ft $at $at)" '(proof (refl))'
            float_rows=$((float_rows+1)); continue ;;
        fadd|fsub|fmul|fdiv) term="(fprim $op $ft $at (flit $format $(hexdec "$b")))"; rt=$ft; value=$(hexdec "$result"); target=$format ;;
        fneg|fof_int) term="(fprim $op $ft $at)"; rt=$ft; value=$(hexdec "$result"); target=$format ;;
        feq|flt|fle|funord) term="(fprim $op $ft $at (flit $format $(hexdec "$b")))"; rt='(int 1 u)'; value=$result; target=u1 ;;
        is_nan|is_inf|is_finite|signbit) term="(fprim $op $ft $at)"; rt='(int 1 u)'; value=$result; target=u1 ;;
        ftrunc) rt=$(int_type "$b"); term="(fprim $op $rt $at)"; value=$result; target=$b ;;
        fconvert) rt="(float $b)"; term="(fprim $op $rt $at)"; value=$(hexdec "$result"); target=$b ;;
        *) echo "unhandled float edge operation: $op" >&2; exit 1 ;;
    esac
    wrong=0; if [[ $value == 0 ]]; then wrong=1; fi
    if [[ $target == binary* ]]; then answer="(flit $target $value)"; mutation="(flit $target $wrong)"
    else answer=$(int_lit "$target" "$value"); mutation=$(int_lit "$target" "$wrong"); fi
    add float-edges "$label-ok" PROVEN "(eq $rt $term $answer)" '(proof (refl))'
    add float-edges "$label-bad" REJECTED "(eq $rt $term $mutation)" '(proof (refl))'
    float_rows=$((float_rows+1))
done < "$root/tests/kernel/float_edges.tsv"
(( float_rows >= 80 )); finish float-edges
printf '%s\n' "$float_rows float edge-table rows, positive/negative result replay passed"

p8='(int 8 u)'; p16='(int 16 u)'; abs='(value 4:pair (int 8 u) (int 16 u))'; arr='(indexed 4 (int 8 u))'
start terms
project="(proj $abs 0 (var 0))"; element="(elem $arr (var 0) (lit 8 u 0))"
add terms proj-ok PROVEN "(forall $abs (eq $p8 $project $project))" "(proof (forall_intro $abs (refl)))"
add terms proj-bad REJECTED "(forall $abs (eq $p16 $project $project))" "(proof (forall_intro $abs (refl)))"
add terms elem-ok PROVEN "(forall $arr (eq $p8 $element $element))" "(proof (forall_intro $arr (refl)))"
add terms elem-bad REJECTED "(forall $arr (eq $p16 $element $element))" "(proof (forall_intro $arr (refl)))"
add terms unbound REJECTED "(eq $p8 (var 0) (var 0))" '(proof (refl))'
add terms noncanonical-type REJECTED '(eq (int 0 u) (var 0) (var 0))' '(proof (refl))'
add terms index-out-of-range REJECTED "(forall $abs (eq $p8 (proj $abs 2 (var 0)) (proj $abs 2 (var 0))))" "(proof (forall_intro $abs (refl)))"
finish terms
start param-order $'\n(define 0 1:d (params (int 8 u) (int 16 u)) (int 8 u) (var 1))'
add param-order good PROVEN '(eq (int 8 u) (call 0 (lit 8 u 23) (lit 16 u 42)) (lit 8 u 23))' '(proof (refl))'
add param-order bad REJECTED '(eq (int 8 u) (call 0 (lit 16 u 42) (lit 8 u 23)) (lit 8 u 23))' '(proof (refl))'
finish param-order
