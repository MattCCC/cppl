#!/usr/bin/env bash
# M6's shared canonical parser must reject malformed input, never synthesize
# a successful document. Assert converter + native statuses separately, then
# also assert the wrapper's externally visible refusal.
set -euo pipefail
[[ $# == 5 ]] || exit 2
root=$1 work=$2 native=$3 emitter=$4 checker=$5
mkdir -p "$work"
kernel=$(sed -n 's/.*kKernelVersion = "\([^"]*\)".*/\1/p' "$root/kernel/include/cppl/kernel/version.hpp")
core=$(sed -n 's/.*kFormalCoreVersion = "\([^"]*\)".*/\1/p' "$root/kernel/include/cppl/kernel/version.hpp")
export CPPL_NATIVE_RECHECK="$native" CPPL_REPLAY_EMITTER="$emitter" CPPL_REFERENCE_CHECKER="$checker"
base="$work/base.evidence"
{ printf '(cppl-evidence 1\n(kernel %d:%s)\n(core %d:%s)\n' "${#kernel}" "$kernel" "${#core}" "$core"
  printf '(definitions)\n(obligations\n(obligation 1:a 1:b 1:c (at 1:d 1 2) 1:e (eq (int 8 u) (lit 8 u 1) (lit 8 u 1)) (premises) (proof (refl)))))\n'; } > "$base"
"$root/tests/formal/compare-evidence.sh" "$base" > "$work/base.out"
grep -q '^PROVEN obligation ' "$work/base.out"
count=0
check_rejected() {
    local file=$1 native_status=0 emitter_status=0 ref_status=0
    "$native" "$file" > "$work/native.out" 2> "$work/native.err" || native_status=$?
    "$emitter" "$file" > "$work/emitter.out" 2> "$work/emitter.err" || emitter_status=$?
    sh "$root/tools/formal/replay.sh" "$file" "$emitter" "$checker" > "$work/reference.out" 2> "$work/reference.err" || ref_status=$?
    if [[ $native_status != 1 || $emitter_status != 3 || $ref_status != 1 || -s "$work/emitter.out" ]] ||
       [[ $(cat "$work/reference.out") != REFUSED ]] || grep -q '^PROVEN obligation ' "$work/native.out"; then
        echo "malformed canonical document was not refused: $file ($native_status/$emitter_status/$ref_status)" >&2; exit 1
    fi
    count=$((count+1))
}
# Every proper truncation, including the missing final newline (canonicality).
size=$(wc -c < "$base")
: > "$work/mutation.evidence"
check_rejected "$work/mutation.evidence"
for ((i=1; i<size; ++i)); do
    head -c "$i" "$base" > "$work/mutation.evidence"; check_rejected "$work/mutation.evidence"
done
for edit in '1s/ 1$/ 2/' '1s/ 1$/ 01/' '1s/ 1$/ -0/' '1s/cppl-evidence/other/' \
    's/(definitions)/(defs)/' 's/(obligations/(obligationz/' 's/(int 8 u)/(int 08 u)/' \
    's/(int 8 u)/(int 8 x)/' 's/(lit 8 u 1)/(lit 8 u 01)/' 's/(lit 8 u 1)/(lit 8 u -0)/' \
    's/(lit 8 u 1)/(lit 8 u 170141183460469231731687303715884105728)/' \
    's/(lit 8 u 1)/(lit 8 u -170141183460469231731687303715884105729)/' \
    's/(int 8 u)/(int 65536 u)/' 's/(refl)/(not_a_rule)/' 's/(refl)/(refl 0)/' \
    's/(premises)/(premises (premise 0: (false)))/' 's/1:a/0:a/' 's/1:a/999:a/' \
    's/1:a/65537:a/' 's/(at 1:d 1 2)/(at 1:d 4294967296 2)/' \
    's/(proof (refl))/(proof (hyp 4294967296))/' 's/(proof (refl))/(proof (hyp -1))/' \
    's/(proof (refl))/(proof (hyp 01))/' 's/(proof (refl))/(proof (refl) (refl))/' \
    's/(proof (refl))/(assumed)/' 's/(proof (refl))/(proof)/' 's/(eq /(eq  /' \
    $'s/(eq /(eq\t/' 's/(int 8 u)/(unrecognized)/'; do
    sed "$edit" "$base" > "$work/mutation.evidence"
    ! cmp -s "$base" "$work/mutation.evidence" || { echo "mutation had no effect: $edit" >&2; exit 1; }
    check_rejected "$work/mutation.evidence"
done
for suffix in ' ' 'x' ')' '(' '\000' '\377' '\015' '\012'; do
    { cat "$base"; printf '%b' "$suffix"; } > "$work/mutation.evidence"
    check_rejected "$work/mutation.evidence"
done
# Bounded file input. The public parser's maximum is 64 MiB.
head -c 67108865 /dev/zero > "$work/oversized.evidence"
check_rejected "$work/oversized.evidence"; rm -f "$work/oversized.evidence"
printf '%s\n' "$count canonical parser and replay boundary mutations refused"
