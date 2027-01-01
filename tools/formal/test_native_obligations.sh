#!/usr/bin/env bash
# Mutation test of the audit of the native proofs: what tests/formal/obligations
# holds is less than an obligation, or a changed specification, and the audit
# has to refuse each for the stated reason and accept the control.
#
#   tools/formal/test_native_obligations.sh
#
# verify_native_obligations.sh has to have passed: its compiled model is used.
set -euo pipefail
root=$(cd "$(dirname "${BASH_SOURCE[0]}")/../.." && pwd)
cd "$root"
audit="$root/tools/formal/audit"
cases="$root/tests/formal/obligations"
source "$root/tools/formal/native_obligations_lib.sh"
source "$root/tools/formal/rocq-env.sh"
out=${CPPL_NATIVE_OBLIGATIONS_DIR:-"$root/build/formal-native-obligations"}
evidence=$(sed -n 's/^tree\t//p' "$out/obligations-passed" 2>/dev/null || true)
if [[ $evidence != "$(bash "$root/tools/formal/native_tree.sh")" ]]; then
    echo "verify_native_obligations.sh has not passed on this tree" >&2
    exit 1
fi
work="$out/mutants"
model="$work/model"
mkdir -p "$model"
# Mutants import compiled modules. The original source, printouts and
# dependency records can stay in the audit directory.
cp -a --reflink=auto "$out/model/"*.vo "$model/"
failed=0
ran=0
result() {
    ran=$((ran + 1))
    if [[ $2 == ok ]]; then printf '%-28s as stated: %s\n' "$1" "$3"; else
        printf '%-28s NOT AS STATED: %s\n' "$1" "$3"; failed=$((failed + 1)); fi
}

# Each answer has its own digest, including an empty answer. Metadata
# and lines before the first answer are not hashed.
printf '%s\n' 'preamble' '@@ Z' 'one' 'premise x' '' 'conclusion y' 'two' '@@ A' > "$work/answers"
{
    printf 'A %s\n' "$(sha256sum < /dev/null | cut -d' ' -f1)"
    printf 'Z %s\n' "$(printf 'one\n\ntwo\n' | sha256sum | cut -d' ' -f1)"
} > "$work/expected"
if obligation_digests "$work/answers" > "$work/current" && cmp -s "$work/expected" "$work/current"; then
    result digest-blocks ok 'boundaries and metadata'
else
    result digest-blocks no 'incorrect SHA-256 input'
fi
for name in no-header unnamed duplicate extra-field; do
    case "$name" in
        no-header) printf '%s\n' 'preamble' ;;
        unnamed) printf '%s\n' '@@ A' '@@' ;;
        duplicate) printf '%s\n' '@@ A' '@@ A' ;;
        extra-field) printf '%s\n' '@@ A B' ;;
    esac > "$work/invalid"
    if obligation_digests "$work/invalid" > /dev/null; then
        result "digest-$name" no 'accepted malformed or duplicate header'
    else
        result "digest-$name" ok 'invalid stream refused'
    fi
done

# A query may name several theorems over several lines. What no query names is
# reported, and a comment that speaks of it is no query.
printf '%s\n' 'Print Assumptions NativeA.one.' '(* Print Assumptions NativeA.four. *)' \
    'Print Assumptions NativeA.two NativeA.Inner.three' '  NativeB.one.' 'Definition four := 4.' > "$work/AuditAsked.v"
printf '%s\n' 'Theorem one : True.' 'Theorem two: True.' 'Corollary three : True.' 'Theorem four(n : nat) : True.' \
    'Lemma five : True.' > "$work/NativeA.v"
printf '%s\n' NativeA.one NativeA.two NativeA.Inner.three NativeB.one > "$work/names"
if obligation_asked "$work/AuditAsked.v" | cmp -s - "$work/names" &&
    [[ $(obligation_unasked "$work/names" "$work/NativeA.v") == NativeA.four ]]; then
    result asked-names ok 'several names in one query'
else
    result asked-names no 'the names of a query are misread'
fi

cp "$cases/NativeObligationMutants.v" "$model"
(cd "$model" && "$COQC" -q -Q . CppL NativeObligationMutants.v) > "$work/mutants.log" 2>&1 ||
    { cat "$work/mutants.log" >&2; echo 'the mutants themselves do not build' >&2; exit 1; }

# The stage that stops a registry row.
stage_of() {
    local id=$1 file="Case_${1//-/_}" log="$work/$1.log"
    if ! awk -f "$audit/obligations.awk" -v extra=NativeObligationMutants "$work/$id.tsv" > "$model/$file.v" 2> "$log"; then
        if grep -q '^malformed obligation' "$log"; then echo registry; else echo broken; fi
        return
    fi
    if ! (cd "$model" && timeout 300 "$COQC" -q -Q . CppL "$file.v") > "$model/$file.out" 2> "$log"; then
        if grep -q 'says_more\|Tactic failure\|follows_from_its_premises' "$log"; then echo says-more
        elif grep -q 'is expected to have type\|Illegal application\|Unable to unify' "$log"; then echo type
        else echo broken; fi
        return
    fi
    if obligation_closed "$model" "$file"; then echo accepted; else echo assumptions; fi
}
while IFS=$'\t' read -r id stage kind theorem statement witness; do
    [[ -n $id && $id != \#* ]] || continue
    if [[ $stage == sentence ]]; then
        printf '%s\n' "(* not Admitted. *) Definition text := \"Axiom a : False.\"%string." "$statement" > "$work/$id.v"
        head -n 1 "$work/$id.v" > "$work/safe.v"
        if obligation_safe "$work/safe.v" 2> /dev/null && ! obligation_safe "$work/$id.v" 2> /dev/null; then
            result "$id" ok sentence; else result "$id" no 'the sentence passed'; fi
        continue
    fi
    printf '%s\t%s\t%s\t%s\t%s\tmutant\n' "$id" "$kind" "$theorem" "$statement" "$witness" > "$work/$id.tsv"
    got=$(stage_of "$id")
    if [[ $got == "$stage" ]]; then result "$id" ok "$got"; else result "$id" no "$got, not $stage"; tail -n 4 "$work/$id.log" >&2; fi
done < "$cases/cases.tsv"

while IFS=$'\t' read -r id records report reason; do
    [[ -n $id && $id != \#* ]] || continue
    awk -v t="$records" 'BEGIN {n = split(t, r, " / "); for (i = 1; i <= n; i++) {split(r[i], f, " "); printf "%s\t%s\t%s\ttest\n", f[1], f[2], f[3]}}' > "$work/$id.records"
    awk -v t="$report" 'BEGIN {n = split(t, r, " / "); for (i = 1; i <= n; i++) print r[i]}' > "$work/$id.report"
    status=0
    awk -f "$audit/relations.awk" "$work/$id.records" "$work/$id.report" > /dev/null 2> "$work/$id.log" || status=$?
    if [[ $reason == - && $status == 0 ]] || { [[ $reason != - && $status == 1 ]] && grep -qF "$reason" "$work/$id.log"; }; then
        result "premise-$id" ok "$reason"; else result "premise-$id" no "status $status: $(head -n 1 "$work/$id.log")"; fi
done < "$cases/relations.tsv"

# A changed specification, against the lock of the real one.
while IFS=$'\t' read -r id module definition anchor replacement; do
    [[ -n $id && $id != \#* ]] || continue
    copy="$work/$id"
    mkdir -p "$copy"
    cp -a --reflink=auto "$out/model/"*.vo "$copy/"
    input="$audit/$module.v"
    if [[ ! -f $input ]]; then input="$root/formal/rocq/$module.v"; fi
    awk -f "$root/tools/formal/mutate.awk" -v anchor="$anchor" -v replacement="$replacement" "$input" |
        awk '/^(Theorem|Lemma) / {proof = 1} !proof {print} /Qed\.$/ {proof = 0}' > "$copy/$module.v" ||
        { result "specification-$id" no 'the anchor does not fit'; continue; }
    echo "$definition" > "$copy/names"
    obligation_printer "$copy/names" > "$copy/Printed.v"
    if ! (cd "$copy" && "$COQC" -q -Q . CppL "$module.v" && "$COQC" -q -Q . CppL Printed.v) > "$copy/Printed.out" 2> "$copy/log"; then
        result "specification-$id" no 'the change does not build'
        tail -n 4 "$copy/log" >&2
        continue
    fi
    obligation_digests "$copy/Printed.out" > "$copy/current"
    grep "^$definition " "$audit/specification.lock" > "$copy/lock" || true
    if grep -Fqx "$definition" "$out/specified" && [[ -s $copy/lock ]] &&
        ! obligation_lock "$copy/lock" "$copy/current" && grep -Fqx "$definition" "$copy/current.changed"; then
        result "specification-$id" ok "$definition changed"; else result "specification-$id" no 'the lock did not notice'; fi
done < "$cases/specification.tsv"

if ((failed > 0)); then echo "obligation mutations: $failed of $ran not as stated" >&2; exit 1; fi
echo "obligation mutations: all $ran as stated"
