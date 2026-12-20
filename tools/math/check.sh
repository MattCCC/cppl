#!/usr/bin/env bash
# SPEC: LAW-002, LAW-003, CXXTYPE-006, CXXTYPE-011, CXXTYPE-012, CXXTYPE-016,
# INDUCT-005, TRUSTED-006, ERASE-003
set -euo pipefail
export LC_ALL=C
here=$(cd "$(dirname "$0")" && pwd)
root=$(cd "$here/../.." && pwd)
out=$root/stdlib/include/cppl/math
cppl=${1:-$root/build/dev/bin/cppl}
recheck=${2:-$root/build/dev/bin/cppl-recheck}
work=${3:-$root/tmp}
mode=${4:-check}
mkdir -p "$work"
work=$(cd "$work" && pwd)
cppl=$(cd "$(dirname "$cppl")" && pwd)/$(basename "$cppl")
recheck=$(cd "$(dirname "$recheck")" && pwd)/$(basename "$recheck")
run=$(mktemp -d "$work/math.XXXXXXXX")
cd "$run"
echo "Evidence directory $run"
mkdir "$run/math"
fail() { echo "$*" >&2; exit 1; }

sort -cu "$here/library.ir"
awk -f "$here/dependencies.awk" "$here/library.ir" > dependency-order
awk -F '\t' '
    $3~/^(Finset|Set|GenericSet)\./ {print > "finset.ir"; next}
    $3~/^Fin\./ {print > "fin.ir"; next}
    $3~/^List\./ {print > "list.ir"; next}
    $3~/^IntervalInt\./ {print > "interval.ir"; next}
    $3~/^BitVec\./ {print > "bitvec.ir"; next}
    {print}' "$here/library.ir" > arithmetic.ir
awk -v rejected="$run/domain.err" -f "$here/direct.awk" -f "$here/decode.awk" arithmetic.ir > trees
awk -v exact="$here/exact-subtraction.txt" -v rejected="$run/translation.err" -f "$here/translate.awk" trees > translated
for source in finset bitvec list fin interval; do
    awk -v rejected="$run/$source.err" -f "$here/$source.awk" "$source.ir" >> translated
done
for err in "$run"/*.err; do
    if [[ -s $err ]]; then cat "$err" >&2; fail "untranslated input"; fi
done
[[ $(wc -l < translated) -eq $(wc -l < "$here/library.ir") ]]
cut -f2 translated > "$run/laws"
cat "$here/local.txt" >> "$run/laws"
sort "$run/laws" | awk -v dir="$run/math" -f "$here/header.awk"
awk -F'[ (]' '{print $2}' "$run/laws" | sort > "$run/names"
count=$(wc -l < "$run/names" | tr -d ' ')
sort -cu names
headers=(math/*.hpp)
for file in "${headers[@]}"; do
    [[ $(wc -l < "$file") -le 1000 ]] || fail "split oversized header $file"
    printf '#include "%s"\n' "$file" >> "$run/client.cpp"
done

# Check cross-header interactions in one translation unit. Only the
# independently replayed proof documents below need to be partitioned.
"$cppl" -std=c++20 -fsyntax-only client.cpp --cppl-emit-projection="$run/all.cpp" \
    --cppl-trust-report > all.report
grep -Eq "^Laws proven: +$count$" all.report
grep -Eq '^Laws trusted: +0$' all.report
awk '!/^#/ && /[^[:space:]]/ {exit 1}' all.cpp || fail "law leaked into combined projection"

verify_batch() {
    local count
    count=$(wc -l < "$2.names" | tr -d ' ')
    ((count>0)) || fail "empty proof batch $2"
    "$cppl" -std=c++20 -fsyntax-only "$2.client.cpp" --cppl-emit-evidence="$run/$1.ev" \
        --cppl-emit-projection="$run/$1.cpp" --cppl-trust-report > "$run/$1.report"
    grep -Eq "^Laws proven: +$count$" "$run/$1.report"
    grep -Eq '^Laws trusted: +0$' "$run/$1.report"
    "$recheck" "$run/$1.ev" > "$run/$1.replay"
    grep -Fq "cppl-recheck: $count proven assumption-free, 0 proven relative to trusted premises, 0 trusted, 0 rejected of $count obligations," "$run/$1.replay"
    awk -F"'" '/^PROVEN obligation .*: law proposition / {print $2}' "$run/$1.replay" | sort > "$1.checked"
    cmp "$2.names" "$1.checked"
    awk '!/^#/ && /[^[:space:]]/ {exit 1}' "$run/$1.cpp" || fail "law leaked into projection"
}
# Keep each serialized document below the kernel's form limit. Each header
# must stand alone, and both passes must account for the entire manifest.
for file in "${headers[@]}"; do
    batch=${file##*/}
    printf '#include "%s"\n' "$file" > "$batch.client.cpp"
    awk -F'[ (]' '/^law / {print $2}' "$file" | sort > "$batch.names"
    verify_batch "$batch.first" "$batch"
    verify_batch "$batch.second" "$batch"
    cmp "$batch.first.ev" "$batch.second.ev"
done
for pass in first second; do
    sort *.hpp."$pass".checked | cmp names -
done
echo "Replayed $count assumption-free laws twice across ${#headers[@]} headers"

# Mutation controls. A missing executable or unrelated diagnostic must fail.
printf '%s\n' 'law math_false(@Z x) proves (x + 1 == x);' > "$run/false.cpp"
if "$cppl" -fsyntax-only "$run/false.cpp" 2> "$run/false.log"; then fail "false law"; fi
grep -q 'kernel-rejection' "$run/false.log"
original=$(grep -l '(refl)' *.hpp.first.ev | sed -n '1p')
[[ -n $original ]] || fail "missing proof mutation target"
awk '!edited {edited=sub(/\(refl\)/,"(hyp 0)")} {print}' "$original" > "$run/edited.ev"
if cmp -s "$original" "$run/edited.ev"; then fail "missing proof mutation"; fi
if "$recheck" "$run/edited.ev" > "$run/edited.log" 2>&1; then fail "edited proof"; fi
grep -q 'REJECTED' "$run/edited.log"
printf '%s\n' 'law math_bad(@Z a) proves (a < a + 1);' 'law math_again(@Z b) proves (b < b + 1);' > "$run/dup"
mkdir "$run/negative"
if awk -v dir="$run/negative" -f "$here/header.awk" "$run/dup" 2> "$run/dup.log"; then fail "duplicate"; fi
grep -q '^duplicate' "$run/dup.log"
printf '%s\n' 'trusted law math_bad(@Z a) proves (a < a);' > trust
if awk -v dir=negative -f "$here/header.awk" trust 2> trust.log; then fail "trust expansion"; fi
grep -q '^unexpected declaration' trust.log
printf '%s\n' 'Z.bad: forall n : Z, @eq Z (Z.div n n) n' > floor
awk -v rejected=floor.err -f "$here/translate.awk" floor > floor.out
grep -Fxq 'Z.bad floor-division' floor.err
[[ ! -s floor.out ]]
awk -F '\t' '$3=="Int.ediv_sign" {sub(/c:Int.instDiv /,"c:Wrong.instDiv "); print}' arithmetic.ir > wrong-div.ir
awk -v rejected=wrong-div.err -f "$here/decode.awk" wrong-div.ir > wrong-div.out
grep -q 'instance' wrong-div.err
[[ ! -s wrong-div.out ]]
awk -F '\t' '$3=="GenericSet.inf_inf_sdiff" {sub(/c:Set.instCompleteAtomicBooleanAlgebra/, "c:Wrong.algebra"); print}' finset.ir > wrong-set.ir
awk -v rejected=wrong-set.err -f "$here/finset.awk" wrong-set.ir > wrong-set.out
grep -q 'type-or-instance' wrong-set.err
[[ ! -s wrong-set.out ]]
awk -F '\t' '$3=="GenericSet.lt_asymm" {sub(/c:Preorder.toLT/, "c:Wrong.toLT"); print}' finset.ir > strict-order.ir
awk -v rejected=strict-order.err -f "$here/finset.awk" strict-order.ir > strict-order.out
grep -q 'type-or-instance' strict-order.err
[[ ! -s strict-order.out ]]
awk -F '\t' '$3=="Finset.disjoint_insert_right" {sub(/c:Finset.partialOrder/, "c:Wrong.order"); print}' finset.ir > disjoint.ir
awk -v rejected=disjoint.err -f "$here/finset.awk" disjoint.ir > disjoint.out
grep -q 'type-or-instance' disjoint.err
[[ ! -s disjoint.out ]]
awk -F '\t' '$3=="IntervalInt.Icc_diff_left" {sub(/c:Set.instSingletonSet/, "c:Wrong.singleton");print}' interval.ir > singleton.ir
awk -v rejected=singleton.err -f "$here/interval.awk" singleton.ir > singleton.out
grep -q 'type-or-instance' singleton.err
[[ ! -s singleton.out ]]
awk -F '\t' '$3=="GenericBool.bihimp_triangle" {sub(/c:BooleanAlgebra.toHImp/,"c:Wrong.imp");print}' arithmetic.ir > wrong-imp.ir
awk -v rejected=wrong-imp.err -f "$here/decode.awk" wrong-imp.ir > wrong-imp.out
grep -q 'instance' wrong-imp.err
[[ ! -s wrong-imp.out ]]
awk -F '\t' '$3=="GenericBool.sdiff_triangle" {sub(/c:BooleanAlgebra.toSDiff/,"c:Wrong.operation");print}' arithmetic.ir > wrong-diff.ir
awk -v rejected=wrong-diff.err -f "$here/decode.awk" wrong-diff.ir > wrong-diff.out
grep -q 'instance' wrong-diff.err
[[ ! -s wrong-diff.out ]]
awk -F '\t' '$3=="Int.isUnit_mul_self" {sub(/c:Int.instMonoid/,"c:Wrong.monoid");print}' arithmetic.ir > wrong-unit.ir
awk -v rejected=wrong-unit.err -f "$here/decode.awk" wrong-unit.ir > wrong-unit.out
grep -q 'instance' wrong-unit.err
[[ ! -s wrong-unit.out ]]
awk -F '\t' '$3=="Stdlib.Arith.PeanoNat.Nat.compare_eq_iff" {
    if(!sub(/comparison:0:1/,"comparison:0:4"))exit 2
    print
}' arithmetic.ir > wrong-tag.ir
awk -v rejected=wrong-tag.err -f "$here/decode.awk" wrong-tag.ir > wrong-tag.out
grep -q 'term' wrong-tag.err
[[ ! -s wrong-tag.out ]]
# A value binder cannot replace the proof required by Fin.pred.
awk -F '\t' '$3=="Fin.succAbove_pred_of_le" {
    sub(/c:Fin.pred v:4 v:2 v:0/,"c:Fin.pred v:4 v:2 v:2");print
}' fin.ir > pred-proof.ir
awk -v rejected=pred-proof.err -f "$here/fin.awk" pred-proof.ir > pred-proof.out
grep -q 'bound-proof' pred-proof.err
[[ ! -s pred-proof.out ]]
grep -F 'math_Z_fdiv_eq_ediv_of_dvd(' laws | grep -Fq '((a % b) < 0) != (b < 0)'
bash "$here/list-tests/check.sh"
bash "$here/decoder-tests/check.sh"
grep -F 'math_Z_div_mod(' laws | grep -Fq '((a % b) < 0) != (b < 0)'
grep -F 'math_Z_emod_lt_of_pos(' laws | grep -Fq '((b == 0) ? a : (((a % b) < 0) ? ((b < 0) ? ((a % b) - b) : ((a % b) + b))'
awk -F '\t' 'BEGIN {OFS=FS} NR==1 {$6="-"; print; exit}' "$here/library.ir" > missing.ir
if awk -f "$here/dependencies.awk" missing.ir 2> deps.log; then fail "missing type dependency"; fi
grep -q '^missing dependency' deps.log
awk -F '\t' 'BEGIN {OFS=FS} NR==1 {$7=$3; print; exit}' "$here/library.ir" > loop.ir
if awk -f "$here/dependencies.awk" loop.ir 2> cycle.log; then fail "dependency cycle"; fi
grep -q '^cycle' cycle.log
awk -F '\t' '$2=="lean" && /c:instAddNat / {sub(/c:instAddNat /,"c:Other.add "); print; exit}' arithmetic.ir > instance.ir
awk -v rejected=instance.err -f "$here/decode.awk" instance.ir > instance.out
grep -q ' instance$' instance.err
[[ ! -s instance.out ]]
awk -F '\t' 'BEGIN {OFS=FS} $3~/^GenericInt\./ {$7="other"; print; exit}' "$here/library.ir" > origin.ir
awk -v rejected=origin.err -f "$here/decode.awk" origin.ir > origin.out
grep -q ' specialization$' origin.err
[[ ! -s origin.out ]]
awk -F '\t' '$3=="BitVec.add_comm" {sub(/c:BitVec v:1 /,"c:BitVec v:0 "); print}' bitvec.ir > width.ir
awk -v rejected=width.err -f "$here/bitvec.awk" width.ir > width.out
grep -q ' type-or-instance$' width.err
[[ ! -s width.out ]]
awk -F '\t' '$3=="Finset.union_comm" {sub(/c:Finset.instUnion/,"c:Finset.instInter"); print}' finset.ir > union.ir
awk -v rejected=union.err -f "$here/finset.awk" union.ir > union.out
grep -q ' type-or-instance$' union.err
[[ ! -s union.out ]]
awk -F '\t' '$3=="List.append_assoc" {sub(/c:List.instAppend/,"c:Other.instAppend"); print}' list.ir > append.ir
awk -v rejected=append.err -f "$here/list.awk" append.ir > append.out
grep -q ' type-or-instance$' append.err
[[ ! -s append.out ]]
awk -F '\t' '$3=="Fin.rev_rev" {sub(/c:Fin.rev /,"c:Other.rev "); print}' fin.ir > rev.ir
awk -v rejected=rev.err -f "$here/fin.awk" rev.ir > rev.out
grep -q ' term$' rev.err
[[ ! -s rev.out ]]
awk -F '\t' '$3=="GenericBool.add_add_add_comm" {sub(/c:instAddBool_mathlib /,"c:Other.add "); print}' arithmetic.ir > wrong-add.ir
awk -v rejected=wrong-add.err -f "$here/decode.awk" wrong-add.ir > wrong-add.out
grep -q 'instance' wrong-add.err
[[ ! -s wrong-add.out ]]
awk -F '\t' '$3=="IntervalInt.Icc_inter_Icc" {sub(/c:instLatticeInt /,"c:Other.order "); print}' interval.ir > lattice.ir
awk -v rejected=lattice.err -f "$here/interval.awk" lattice.ir > lattice.out
grep -q ' type-or-instance$' lattice.err
[[ ! -s lattice.out ]]
grep -Fq 'math_Nat_sub_0_le(@N n, @N m) proves ((((((n < m) ? @N(0) : (n - m)) == 0)' laws
grep -Fq 'math_Z_lt_toNat(@N m, @Z n) proves ((((m < @N((n < 0) ? @Z(0) : n))' laws
grep -Fq 'math_Bool_xorb_comm(bool b, bool x1) proves (((b != x1) == (x1 != b)))' laws
grep -Fq 'math_Nat_div_le_self(@N n, @N k) proves ((((k == 0) ? @N(0) : (n / k)) <= n))' laws
grep -Fq 'math_Nat_dist_comm(@N n, @N m) proves ((((n < m) ? (m - n) : (n - m))' laws
grep -Fq 'math_Z_even_opp(@Z n) proves (((((0 - n) % 2) == 0) == ((n % 2) == 0)))' laws
grep -Fq 'math_Pos_sub_le(@N p, @N q) expects ((0 < p) && (0 < q) && (p <= q)) proves ((((p <= q) ? @N(1) : (p - q)) == 1))' laws

case $mode in
    generate) mkdir -p "$out"; cp "$run/math/"*.hpp "$out/" ;;
    check) ;;
    *) fail "expected check or generate" ;;
esac
for file in "$run/math/"*.hpp "$out/"*.hpp; do
    cmp "$run/math/${file##*/}" "$out/${file##*/}"
done

cp "$here/use.cpp.in" use.cpp
"$cppl" -std=c++20 -I"$root/stdlib/include" -fsyntax-only use.cpp --cppl-trust-report > use.log
grep -Eq 'by a written proof: +1$' use.log
tail -n +2 use.cpp > missing.cpp
if "$cppl" -std=c++20 -fsyntax-only missing.cpp 2> missing.log; then fail "missing dependency"; fi
grep -Fq "no proof or assumed premise named 'math_Z_square_nonneg'" missing.log
