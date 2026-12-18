#!/usr/bin/env bash
# Fault-injection tests for the adapters, runnable without Coq or the compiler.
# The mock executables never claim proof correctness: they only simulate a
# process boundary and force each error/exit path of the real shell adapters.
set -euo pipefail
[[ $# == 2 ]] || exit 2
root=$1 work=$2
mkdir -p "$work"
export MOCK_WORK="$work"
for name in native emitter checker; do
    cat > "$work/$name" <<'MOCK'
#!/usr/bin/env bash
set -euo pipefail
name=${0##*/}
cat "$MOCK_WORK/$name.stdout"
cat "$MOCK_WORK/$name.stderr" >&2
read -r status < "$MOCK_WORK/$name.status"
exit "$status"
MOCK
    chmod +x "$work/$name"
    : > "$work/$name.stderr"
done
export CPPL_NATIVE_RECHECK="$work/native" CPPL_REPLAY_EMITTER="$work/emitter" CPPL_REFERENCE_CHECKER="$work/checker"
compare="$root/tests/formal/compare-evidence.sh"
: > "$work/input.evidence"
set_mock() { printf '%s' "$2" > "$work/$1.stdout"; printf '%s\n' "$3" > "$work/$1.status"; }
summary0='cppl-recheck: 0 proven assumption-free, 0 proven relative to trusted premises, 0 trusted, 0 rejected of 0 obligations'
summary1='cppl-recheck: 1 proven assumption-free, 0 proven relative to trusted premises, 0 trusted, 0 rejected of 1 obligations'
summary2='cppl-recheck: 1 proven assumption-free, 1 proven relative to trusted premises, 1 trusted, 1 rejected of 4 obligations'
prove=$'PROVEN obligation 0: a\n'"$summary1"$'\n'
mixed=$'PROVEN obligation 0: a\nRELATIVE obligation 1: b\nTRUSTED obligation 2: c\nREJECTED obligation 3: d\n'"$summary2"$'\n'
mixedref=$'PROVEN 0\nRELATIVE 1 "sensor"\nTRUSTED 2 "c"\nREJECTED 3\nCOMPLETE 4\n'
count=0
check() {
    local expected=$1 status=0
    "$compare" "$work/input.evidence" > "$work/result.out" 2> "$work/result.err" || status=$?
    [[ $expected == "$status" ]] || { cat "$work/result.out" "$work/result.err" >&2; exit 1; }
    if [[ $expected == 70 ]]; then
        [[ ! -s "$work/result.out" ]]; grep -q 'differential disagreement' "$work/result.err"
    else
        cmp "$work/native.stdout" "$work/result.out"
    fi
    count=$((count+1))
}
stage_wire() {
    local wire='(ReplayDocument x x (L) (L' i
    for ((i=0; i<$1; ++i)); do
        wire+=" (ReplayObligation x$(printf '%02x' "$i") (L) PFalse (Assumption x74))"
    done
    set_mock emitter "$wire))"$'\n' 0
}
stage_wire 1
set_mock native "$prove" 0; set_mock checker $'PROVEN 0\nCOMPLETE 1\n' 0; check 0
stage_wire 0
set_mock native "$summary0"$'\n' 0; set_mock checker $'COMPLETE 0\n' 0; check 0
stage_wire 4
set_mock native "$mixed" 1; set_mock checker "$mixedref" 1; check 1
# Every disagreement remains fatal even when both processes exit identically.
for mismatch in $'RELATIVE 0\nRELATIVE 1\nTRUSTED 2\nREJECTED 3\nCOMPLETE 4\n' \
    $'PROVEN 0\nTRUSTED 1\nRELATIVE 2\nREJECTED 3\nCOMPLETE 4\n' \
    $'PROVEN 0\nRELATIVE 1\nTRUSTED 2\nREJECTED 3\nCOMPLETE 3\n' \
    $'PROVEN 0\nRELATIVE 1\nTRUSTED 2\nREJECTED 3\n' \
    "$mixedref"$'PROVEN 4\n' '' $'REFUSED\n'; do
    set_mock checker "$mismatch" 1; check 70
done
set_mock checker "${mixedref/ \"sensor\"/}" 1; check 70
set_mock checker "$mixedref" 1
set_mock native "${mixed/1 trusted/0 trusted}" 1; check 70
set_mock native "$mixed"$'PROVEN obligation 4: unexpected\n' 1; check 70
set_mock native "$mixed" 1
set_mock checker "$mixedref" 0; check 70
set_mock checker "$mixedref" 2; check 70
set_mock checker "$mixedref" 137; check 70
set_mock native "$mixed" 0; set_mock checker "$mixedref" 0; check 70
set_mock native '' 0; set_mock checker $'REFUSED\n' 0; check 70
set_mock native '' 1; set_mock emitter '' 3; check 1
# Missing or failed converter/checker never falls back to native acceptance.
set_mock native "$prove" 0
for failure in 1 2 4 126 127 137; do set_mock emitter '' "$failure"; check 70; done
stage_wire 1
set_mock checker '' 2; check 70
set_mock checker $'PROVEN 0\n' 2; check 70
saved=$CPPL_REFERENCE_CHECKER; export CPPL_REFERENCE_CHECKER="$work/not-installed"; check 70
export CPPL_REFERENCE_CHECKER="$saved"
saved=$CPPL_REPLAY_EMITTER; export CPPL_REPLAY_EMITTER="$work/not-installed"; check 70
export CPPL_REPLAY_EMITTER="$saved"
# Both adapters propagate errors when called with the wrong number of args.
status=0; "$compare" > /dev/null 2>&1 || status=$?; [[ $status == 70 ]]; count=$((count+1))
status=0; sh "$root/tools/formal/replay.sh" > /dev/null 2>&1 || status=$?; [[ $status == 2 ]]; count=$((count+1))
printf '%s\n' "$count adapter protocol fault-injection assertions passed"
