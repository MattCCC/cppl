#!/usr/bin/env bash
# Reuse every test (including malicious evidence mutations) in proof_evidence.sh.
set -euo pipefail
[[ $# == 6 ]] || exit 2
compiler=$1 fixtures=$2 work=$3 native=$4 emitter=$5 checker=$6
root=$(cd "$(dirname "$0")/../.." && pwd)
export CPPL_NATIVE_RECHECK="$native" CPPL_REPLAY_EMITTER="$emitter" CPPL_REFERENCE_CHECKER="$checker"
mkdir -p "$work"
compare="$root/tests/formal/compare-evidence.sh"
bash "$root/tests/e2e/proof_evidence.sh" "$compiler" "$fixtures" "$work" "$compare"

# The evidence fuzzer checks each raw seed and the same bytes with a current
# header prefixed. Both paths go through the real canonical parser.
kernel=$(sed -n 's/.*kKernelVersion = "\([^"]*\)".*/\1/p' "$root/kernel/include/cppl/kernel/version.hpp")
core=$(sed -n 's/.*kFormalCoreVersion = "\([^"]*\)".*/\1/p' "$root/kernel/include/cppl/kernel/version.hpp")
[[ -n $kernel && -n $core ]] || exit 1
shopt -s nullglob
seeds=("$root"/tests/fuzz/corpus/evidence/*)
(( ${#seeds[@]} > 0 )) || exit 1
for seed in "${seeds[@]}"; do
    status=0
    "$compare" "$seed" > /dev/null || status=$?
    (( status <= 1 )) || exit 1
    { printf '(cppl-evidence 1\n(kernel %d:%s)\n(core %d:%s)\n' "${#kernel}" "$kernel" "${#core}" "$core"; cat "$seed"; } > "$work/prefixed.evidence"
    status=0
    "$compare" "$work/prefixed.evidence" > /dev/null || status=$?
    (( status <= 1 )) || exit 1
done
# Direct wire injection, extra data and invalid constructor names must be an
# execution failure (2), not a logical acceptance or a successful empty check.
for value in '(ReplayDocument x x (L) (L)) trailing' '(Unknown)' '(ReplayDocument' '(CertificateCase -1 (L) (L) (FarkasSum (L)))'; do
    printf '%s\n' "$value" > "$work/bad.wire"
    status=0
    "$checker" "$work/bad.wire" > "$work/bad.out" 2> "$work/bad.err" || status=$?
    [[ $status == 2 ]] || { echo "wire input returned unexpected status $status" >&2; exit 1; }
    [[ ! -s "$work/bad.out" ]] || exit 1
done
printf '%s\n' 'M6: existing build evidence, tampering and raw evidence fuzz corpus compared'
