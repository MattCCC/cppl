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
fail() { echo "$*" >&2; exit 1; }

bash "$here/ports/check-admission.sh"
bash "$here/render.sh" "$here/library.ir" "$run"
bash "$here/ports/check-recovery.sh" "$run"
bash "$here/families/check.sh"
bash "$here/word-tests/check.sh"
cut -f1 translated | sort > selected.ids
sort -cu "$here/direct-truncation.txt"
awk '/\((Nat\.(div|modulo)|Z\.(quot|rem)) / {sub(/:$/,"",$1);print $1}' trees |
    sort > truncation.ids
comm -23 "$here/direct-truncation.txt" truncation.ids > stale.truncation
[[ ! -s stale.truncation ]] || fail "stale direct division entry"
printf '%s\n' 'Nat.div_0_r: forall a : nat, (@eq nat (Nat.div a O) O)' \
    'Nat.mod_0_r: forall a : nat, (@eq nat (Nat.modulo a O) a)' |
    awk -v manifest="$here/direct-truncation.txt" -f "$here/truncation.awk" |
    awk -v rejected=zero.err -f "$here/translate.awk" > zero.out
[[ $(<zero.err) == 'Nat.mod_0_r reflexive' && $(wc -l < zero.out) -eq 1 &&
    $(<zero.out) == *'(@N(0) == 0)'* ]] || fail "zero branch translation"
if echo 'Nat.div_lt: forall a : nat, (@eq nat (Nat.div a O) O)' |
    awk -v manifest="$here/direct-truncation.txt" -f "$here/truncation.awk"; then
    fail "missing division premise"
fi
if grep -Eq ' [%/] ' zero.out; then fail "literal zero divisor"; fi
for forms in proof-forms guard-forms implication-forms; do
    sort -cu "$here/$forms.txt"
    comm -23 "$here/$forms.txt" selected.ids > unused.forms
    [[ ! -s unused.forms ]] || fail "stale proof presentation"
done
cut -f1 "$here/alternative-forms.tsv" > alternative.ids
sort -cu alternative.ids
comm -23 alternative.ids selected.ids > unused.forms
[[ ! -s unused.forms ]] || fail "stale alternate proof presentation"
awk -F '\t' '
    NR==FNR {live[$1]=1;next}
    NF!=2 || retired[$1]++ || ($1 in live) || ($2!="-" && !($2 in live)) {exit 2}
' names "$here/retired.tsv" || fail "stale retired name or replacement"
count=$(wc -l < "$run/names" | tr -d ' ')
headers=(math/*.hpp)
for file in "${headers[@]}"; do
    [[ $(wc -l < "$file") -le 1000 ]] || fail "split oversized header $file"
    printf '#include "%s"\n' "$file" >> "$run/client.cpp"
done

# Check cross-header interactions in one translation unit. Only the
# independently replayed proof documents below need to be partitioned.
verify_combined() {
    "$cppl" -std=c++20 -fsyntax-only client.cpp --cppl-emit-projection="$run/all.cpp" \
        --cppl-trust-report > all.report
    grep -Eq "^Laws proven: +$count$" all.report
    grep -Eq '^Laws trusted: +0$' all.report
    awk '!/^#/ && /[^[:space:]]/ {exit 1}' all.cpp || fail "law leaked into combined projection"
}

# A replay of a batch proves, assumption-free, the proposition of each Law of
# the batch exactly once and nothing else, except at most one obligation per
# Law of the batch that its premises are well defined (SPEC CONTRACT-024).
# The summary counts exactly these obligations, all proven.
check_replay() {
    local replay=$1 names=$2 prefix=$3 total
    : > "$prefix.checked"
    : > "$prefix.premises"
    awk -F"'" -v laws="$prefix.checked" -v premises="$prefix.premises" '
        /^[A-Z]+ obligation / {
            if (NF == 3 && $1 ~ /^PROVEN obligation [^ ]+: law proposition $/) {
                print $2 > laws
            } else if (NF == 3 && $1 ~ /^PROVEN obligation [^ ]+: operation has defined behavior $/ &&
                       sub(/ premise definedness$/, "", $2)) {
                print $2 > premises
            } else {
                exit 1
            }
        }' "$replay" || return 1
    sort -o "$prefix.checked" "$prefix.checked" || return 1
    sort -o "$prefix.premises" "$prefix.premises" || return 1
    cmp -s "$names" "$prefix.checked" || return 1
    sort -cu "$prefix.premises" 2> /dev/null || return 1
    [[ -z $(comm -23 "$prefix.premises" "$names") ]] || return 1
    total=$(($(wc -l < "$names") + $(wc -l < "$prefix.premises")))
    grep -Fq "cppl-recheck: $total proven assumption-free, 0 proven relative to trusted premises, 0 trusted, 0 rejected of $total obligations," "$replay"
}

verify_batch() {
    local count
    count=$(wc -l < "$2.names" | tr -d ' ')
    ((count>0)) || fail "empty proof batch $2"
    "$cppl" -std=c++20 -fsyntax-only "$2.client.cpp" --cppl-emit-evidence="$run/$1.ev" \
        --cppl-emit-projection="$run/$1.cpp" --cppl-trust-report > "$run/$1.report"
    grep -Eq "^Laws proven: +$count$" "$run/$1.report"
    grep -Eq '^Laws trusted: +0$' "$run/$1.report"
    "$recheck" "$run/$1.ev" > "$run/$1.replay"
    check_replay "$run/$1.replay" "$2.names" "$1" || fail "unexpected replay of $2"
    awk '!/^#/ && /[^[:space:]]/ {exit 1}' "$run/$1.cpp" || fail "law leaked into projection"
}
# Keep each serialized document below the kernel's form limit. Each header
# must stand alone, and both passes must account for the entire manifest.
verify_header() {
    local file=$1 batch=${1##*/}
    printf '#include "%s"\n' "$file" > "$batch.client.cpp"
    awk -F'[ (]' '/^law / {print $2}' "$file" | sort > "$batch.names"
    verify_batch "$batch.first" "$batch"
    verify_batch "$batch.second" "$batch"
    cmp "$batch.first.ev" "$batch.second.ev"
}
jobs=${CPPL_MATH_JOBS:-1}
[[ $jobs =~ ^[1-8]$ ]] || fail "expected 1 to 8 workers"
pids=()
failed=0
# The combined client and each header write disjoint files. Reserve one
# worker for the combined client and distribute the largest headers first.
# Each worker keeps both evidence passes for a header together.
if ((jobs == 1)); then
    verify_combined
else
    verify_combined &
    pids+=("$!")
    jobs=$((jobs - 1))
fi
for file in "${headers[@]}"; do
    printf '%s\t%s\n' "$(wc -c < "$file")" "$file"
done | sort -nr > header.sizes
verify_partition() {
    local worker=$1 index=0 bytes file
    while IFS=$'\t' read -r bytes file; do
        if ((index % jobs == worker)); then
            verify_header "$file" </dev/null
        fi
        index=$((index + 1))
    done < header.sizes
}
for ((worker=0; worker<jobs; worker++)); do
    verify_partition "$worker" &
    pids+=("$!")
done
for pid in "${pids[@]}"; do
    wait "$pid" || failed=1
done
((failed==0)) || fail "math library validation failed"
for pass in first second; do
    sort *.hpp."$pass".checked | cmp names -
done
echo "Replayed $count assumption-free laws twice across ${#headers[@]} headers"

# Mutation controls. A missing executable or unrelated diagnostic must fail.
printf 'List.test\n' > guard.ids
printf 'List.test\tlaw math_List_test(@Seq<@Z> s, @N i) proves (((i < size(s)) ==> ((at(s, i) == 1) && (i == 0))));\n' > guard.tsv
printf 'List.test\tlaw math_List_test(@Seq<@Z> s, @N i) proves (((!(i < size(s))) || ((at(s, i) == 1) ? (i == 0) : false)));\n' > expected.tsv
awk -v manifest=guard.ids -f "$here/guard-form.awk" guard.tsv | cmp - expected.tsv
printf 'List.test\tlaw math_List_test(@Seq<@Z> s, @N i) proves (((i < size(s)) ? ((at(s, i) == 1) && (i == 0)) : true));\n' > branch.tsv
awk -v trial=1 -v conditional=1 -f "$here/guard-form.awk" guard.tsv | cmp - branch.tsv
printf 'List.test\tlaw math_List_test(@Seq<@Z> s, @N i) proves (((!(i < size(s))) || ((at(s, i) == 1) && (i == 0))));\n' > disjunction.tsv
awk -v trial=1 -v disjunction=1 -f "$here/guard-form.awk" guard.tsv | cmp - disjunction.tsv
printf 'List.test\tlaw math_List_test(@N i, @N j) proves (((i == 0) ==> (j == 0)));\n' > implication.tsv
printf 'List.test\tlaw math_List_test(@N i, @N j) proves ((!((i == 0) && (!(j == 0)))));\n' > dual.tsv
awk -v trial=1 -v dual=1 -f "$here/guard-form.awk" implication.tsv | cmp - dual.tsv
printf 'List.test\tdual\n' > conflict.tsv
printf 'List.test\tlaw math_List_test(@Seq<@Z> s) expects ((size(s) > 0)) proves ((forall (@N i) { ((i < size(s)) ==> (exists (@Z e) { (at(s, i) == e) })) }));\n' |
    awk -v trial=1 -v quantified=1 -f "$here/guard-form.awk" > quantified.tsv
printf 'List.test\tlaw math_List_test(@Seq<@Z> s) expects ((size(s) > 0)) proves ((!(exists (@N i) { (!((i < size(s)) ==> (!(forall (@Z e) { (!(at(s, i) == e)) })))) })));\n' |
    cmp - quantified.tsv
printf 'Nat.test\tlaw math_Nat_test(@N a, @N b) expects ((b != 0)) proves (((a / b) == a));\n' |
    awk -v trial=1 -v ordered=1 -f "$here/guard-form.awk" > ordered.tsv
printf 'Nat.test\tlaw math_Nat_test(@N a, @N b) expects ((b != 0)) proves ((((a / b) <= a) && (a <= (a / b))));\n' |
    cmp - ordered.tsv
awk -v trial=1 -v ordered=1 -f "$here/guard-form.awk" guard.tsv > unordered.tsv
[[ ! -s unordered.tsv ]] || fail "non-scalar order rewrite"
if awk -v manifest=guard.ids -v alternatives=conflict.tsv -f "$here/guard-form.awk" guard.tsv > changed.tsv; then
    fail "conflicting proof presentation"
fi
printf 'List.test\tlaw math_List_test(@N i) proves ((i == 0));\n' > no-guard.tsv
if awk -v manifest=guard.ids -f "$here/guard-form.awk" no-guard.tsv > changed.tsv; then
    fail "guarded form without a connective"
fi
printf 'Finset.test\tlaw math_Finset_test(@Set<@Z> s1, @Z item) proves ((contains(s1, item) && false));\n' > form.tsv
printf 'Finset.test\n' > form.ids
awk -v manifest=form.ids -f "$here/proof-form.awk" form.tsv | { grep -Fq '? false : false' && cat > /dev/null; }
sed 's/ : false)/ : true)/' "$here/proof-form.awk" > wrong-form.awk
if awk -v manifest=form.ids -f wrong-form.awk form.tsv 2> form.err; then fail "changed truth table"; fi
grep -q 'truth table mismatch' form.err
sed 's/contains(/at(/' form.tsv > partial.tsv
if awk -v manifest=form.ids -f "$here/proof-form.awk" partial.tsv 2> partial.err; then fail "partial lookup"; fi
grep -q 'unexpected atom' partial.err
for operation in '/' '%' '-'; do
    printf 'Nat.test\tlaw math_Nat_test(@N x, @N y) proves (((x %s y) == 0));\n' "$operation" > partial.tsv
    printf 'Nat.test\n' > form.ids
    if awk -v manifest=form.ids -f "$here/proof-form.awk" partial.tsv 2> partial.err; then fail "partial arithmetic"; fi
    [[ -s partial.err ]] || fail "missing diagnostic for partial arithmetic"
done
printf '%s\n' 'law math_false(@Z x) proves (x + 1 == x);' > "$run/false.cpp"
if "$cppl" -fsyntax-only "$run/false.cpp" 2> "$run/false.log"; then fail "false law"; fi
grep -q 'kernel-rejection' "$run/false.log"
original=$(grep -l '(refl)' *.hpp.first.ev | sed -n '1p')
[[ -n $original ]] || fail "missing proof mutation target"
awk '!edited {edited=sub(/\(refl\)/,"(hyp 0)")} {print}' "$original" > "$run/edited.ev"
if cmp -s "$original" "$run/edited.ev"; then fail "missing proof mutation"; fi
if "$recheck" "$run/edited.ev" > "$run/edited.log" 2>&1; then fail "edited proof"; fi
grep -q 'REJECTED' "$run/edited.log"
# A replay keeps at most one definedness obligation per Law of its own batch,
# all proven. Each altered replay states a summary that counts its lines as
# proven, so only the check it targets can refuse it.
replay=${original%.ev}.replay
batch=${original%.first.ev}
first=$(comm -23 "$batch.names" "$batch.first.premises" | sed -n '1p')
[[ -n $first ]] || fail "missing replay mutation target"
replayed() {
    local total
    { grep '^[A-Z]* obligation ' "$replay"; cat; } > "$1"
    total=$(wc -l < "$1" | tr -d ' ')
    printf 'cppl-recheck: %s proven assumption-free, 0 proven relative to trusted premises, 0 trusted, 0 rejected of %s obligations, by control\n' \
        "$total" "$total" >> "$1"
}
premise() {
    printf 'PROVEN obligation 0: operation has defined behavior '\''%s premise definedness'\'' at control.hpp:1:1\n' "$1"
}
premise "$first" | replayed owed.replay
check_replay owed.replay "$batch.names" owed || fail "premise definedness of a Law of the batch"
premise outside.batch | replayed outside.replay
if check_replay outside.replay "$batch.names" outside; then fail "premise definedness outside the batch"; fi
{ premise "$first"; premise "$first"; } | replayed twice.replay
if check_replay twice.replay "$batch.names" twice; then fail "repeated premise definedness"; fi
premise "$first" | sed 's/^PROVEN/REJECTED/' | replayed refused.replay
if check_replay refused.replay "$batch.names" refused; then fail "rejected premise definedness"; fi
: | replayed exact.replay
sed 's/^cppl-recheck: \([0-9]*\) proven assumption-free, 0 proven relative to trusted premises, 0 trusted, 0 rejected of \([0-9]*\) /cppl-recheck: \1 proven assumption-free, 0 proven relative to trusted premises, 0 trusted, 0 rejected of 1\2 /' exact.replay > counted.replay
if check_replay counted.replay "$batch.names" counted; then fail "miscounted replay"; fi
printf '%s\n' 'law math_bad(@Z a) proves (a < a + 1);' 'law math_again(@Z b) proves (b < b + 1);' > "$run/dup"
mkdir "$run/negative"
if awk -v dir="$run/negative" -f "$here/header.awk" "$run/dup" 2> "$run/dup.log"; then fail "duplicate"; fi
grep -q '^duplicate' "$run/dup.log"
printf '%s\n' 'trusted law math_bad(@Z a) proves (a < a);' > trust
if awk -v dir=negative -f "$here/header.awk" trust 2> trust.log; then fail "trust expansion"; fi
head -1 "$here/sealed-headers.tsv" > reserved
cat reserved reserved > repeated
for bad in reserved repeated; do
    if awk -v dir=negative -v sealed="$bad" -f "$here/header.awk" /dev/null 2> reservation.log; then
        fail "invalid header reservation"
    fi
done
grep -q 'invalid header reservation' reservation.log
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
grep -F 'math_Z_fdiv_eq_ediv_of_dvd(' laws | { grep -Fq '((a % b) < 0) != (b < 0)' && cat > /dev/null; }
bash "$here/list-tests/check.sh"
bash "$here/decoder-tests/check.sh"
# A payload read cannot substitute another parameter for its membership proof.
awk -F '\t' '$3=="Std.ExtHashMap.getElem_eq_getD" {
    if(!sub(/v:0 a:9 c:Std.ExtHashMap.getD@/,"v:1 a:9 c:Std.ExtHashMap.getD@"))exit 2
    print
}' dictionary.ir > wrong-proof.ir
bash "$here/family.sh" dictionary wrong-proof.ir wrong-proof > wrong-proof.out
grep -q 'decode-lookup-proof$' wrong-proof/unsupported
[[ ! -s wrong-proof.out ]]
# A namespace alone cannot establish the domain. Reject a lookalike
# inductive and retain the established route for primary modules.
awk -F '\t' -f "$here/direct.awk" -f - /dev/null <<'AWK'
BEGIN {
    name="Stdlib.ZArith.Zabs.Zabs_nat_le"
    ty="p:n i:Corelib.Numbers.BinNums.Z:0 x"
    if(directStdlib(name,ty)!="Z.ext_Stdlib_dZArith_dZabs_dZabs_unat_ule")exit 1
    if(directStdlib("Stdlib.ZArith.BinInt.Z.add",ty)!="")exit 1
    if(directStdlib(name,"p:n i:Corelib.Numbers.BinNums.Z:1 x")!="")exit 1
    if(directStdlib(name,"p:n i:Corelib.Numbers.BinNums.N:0 x")!~/^BN\.ext_/)exit 1
    if(directStdlib(name,"p:n i:Corelib.Numbers.BinNums.positive:0 x")!~/^Pos\.ext_/)exit 1
    if(directStdlib(name,"p:n i:Corelib.Numbers.BinNums.positive:1 x")!="")exit 1
    if(collectionName("List.Perm.reverse")!="List.qualified_Perm_2ereverse")exit 1
    if(collectionName("List.Perm_2e.reverse")!="List.qualified_Perm_5f2e_2ereverse")exit 1
    if(collectionName("List.reverse")!="")exit 1
    if(collectionName("List.take₂")!="List.qualified_take_e2_82_82")exit 1
}
AWK
grep -F 'math_Z_div_mod(' laws | { grep -Fq '((a % b) < 0) != (b < 0)' && cat > /dev/null; }
grep -F 'math_Z_emod_lt_of_pos(' laws | { grep -Fq '((b == 0) ? a : (((a % b) < 0) ? ((b < 0) ? ((a % b) - b) : ((a % b) + b))' && cat > /dev/null; }
awk -F '\t' 'BEGIN {OFS=FS} NR==1 {$6="-"; print; exit}' "$here/library.ir" > missing.ir
if awk -f "$here/dependencies.awk" missing.ir 2> deps.log; then fail "missing type dependency"; fi
grep -q '^missing dependency' deps.log
awk -F '\t' 'BEGIN {OFS=FS} NR==1 {$7=$3; print; exit}' "$here/library.ir" > loop.ir
if awk -f "$here/dependencies.awk" loop.ir 2> cycle.log; then fail "dependency cycle"; fi
grep -q '^cycle' cycle.log
awk -F '\t' 'BEGIN {OFS=FS} $3~/^Rewritten/ {
    $6=$6 ",_private.Specialize.0._simp_1"; print; exit
}' "$here/library.ir" > temporary.ir
if awk -f "$here/dependencies.awk" temporary.ir 2> temporary.log; then
    fail "local simplifier dependency accepted"
fi
grep -q '^temporary simplifier dependency' temporary.log
awk -F '\t' '$2=="lean" && /c:instAddNat / {sub(/c:instAddNat /,"c:Other.add "); print; exit}' arithmetic.ir > instance.ir
awk -v rejected=instance.err -f "$here/direct.awk" -f "$here/decode.awk" instance.ir > instance.out
grep -q ' instance$' instance.err
[[ ! -s instance.out ]]
awk -F '\t' 'BEGIN {OFS=FS} $3~/^GenericInt\./ {$7="other"; print; exit}' "$here/library.ir" > origin.ir
awk -v rejected=origin.err -f "$here/decode.awk" origin.ir > origin.out
grep -q ' specialization$' origin.err
for mutation in origin carrier; do
    awk -F '\t' -v mutation="$mutation" 'BEGIN {OFS=FS}
        $3~/^Nested(Int|Nat)\./ {
            if(mutation=="origin") $7="other"
            else if($3~/^NestedInt\./) sub(/^NestedInt/,"NestedNat",$3)
            else sub(/^NestedNat/,"NestedInt",$3)
            print; exit
        }' "$here/library.ir" > nested.ir
    awk -v rejected=nested.err -f "$here/direct.awk" -f "$here/decode.awk" nested.ir > nested.out
    [[ -s nested.ir && ! -s nested.out ]] || fail "nested specialization $mutation"
    grep -q ' namespace$' nested.err
done
[[ ! -s origin.out ]]
awk -F '\t' 'BEGIN {OFS=FS} $3~/^NestedSet\./ {$7="other"; print; exit}' \
    "$here/library.ir" > forged-set.ir
[[ -s forged-set.ir ]] || fail "missing nested set mutation target"
if awk -v routeSet=1 -v rejected=set.err -f "$here/direct.awk" -f "$here/finset.awk" \
        forged-set.ir > forged-set.out; then
    fail "altered nested set origin"
fi
[[ ! -s forged-set.out ]] || fail "translated forged nested set"
awk -F '\t' 'BEGIN {OFS=FS} $3~/^NestedBool\./ {
    sub(/ c:Bool /," c:Int ",$5); print; exit
}' "$here/library.ir" > forged-bool.ir
awk -v rejected=forged-bool.err -f "$here/direct.awk" -f "$here/decode.awk" \
    forged-bool.ir > forged-bool.out
grep -q ' namespace$' forged-bool.err
[[ ! -s forged-bool.out ]] || fail "altered Boolean carrier"
awk -F '\t' 'BEGIN {OFS=FS} $3~/^LogicBool\./ {
    sub(/p:b c:Bool /,"p:b c:Nat ",$5); print; exit
}' "$here/library.ir" > forged-prop.ir
awk -v rejected=forged-prop.err -f "$here/direct.awk" -f "$here/decode.awk" \
    forged-prop.ir > forged-prop.out
grep -q ' namespace$' forged-prop.err
[[ ! -s forged-prop.out ]] || fail "altered propositional instance"
awk -F '\t' 'BEGIN {OFS=FS} $3~/^ExposedInt\./ {
    original=$3
    sub(/^ExposedInt/,"ExposedNat",$3); print
    $3=original; $7=$7 "_other"; print; exit
}' "$here/library.ir" > forged-exposed.ir
awk -v rejected=forged-exposed.err -f "$here/direct.awk" -f "$here/decode.awk" \
    forged-exposed.ir > forged-exposed.out
[[ ! -s forged-exposed.out && $(grep -c ' namespace$' forged-exposed.err) == 2 ]] ||
    fail "altered unfolded instance or proof edge"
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
# A transposed default/index or an erased carrier pointing at a sequence
# must be rejected before attempting reconstruction.
awk -F '\t' '$3=="Stdlib.Lists.List.nth_skipn" {
    sub(/ListDef.nth v:4 v:1 /,"ListDef.nth v:4 v:0 "); print
}' list.ir > wrong-nth.ir
awk -F '\t' '$3=="mathcomp.boot.seq.last_rcons" {
    sub(/seq.last v:3 /,"seq.last v:1 "); print
}' list.ir > wrong-last.ir
awk -v rejected=native.err -f "$here/direct.awk" -f "$here/rocq-list.awk" -f "$here/list.awk" \
    wrong-nth.ir wrong-last.ir > native.out
grep -qx 'List.rocq_std_nth_skipn variable' native.err
grep -qx 'List.rocq_mc_last_rcons type-or-instance' native.err
[[ ! -s native.out ]]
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
