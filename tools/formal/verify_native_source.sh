#!/usr/bin/env bash
# This gate proves only the admitted source fragment, not M7 as a whole.
# No LLVM-SMT translator, solver, BRiCk, or extraction is used by this gate.
set -euo pipefail
root=$(cd "$(dirname "${BASH_SOURCE[0]}")/../.." && pwd)
cd "$root"
out=${CPPL_NATIVE_SOURCE_DIR:-"$root/build/formal-native-source"}
mkdir -p "$out"
out=$(cd "$out" && pwd)
if ! mkdir "$out/.native-source-lock" 2>/dev/null; then
    if [ -d "$out/.native-source-lock" ]; then
        echo "native source gate already running: $out" >&2
    else
        echo "native source gate cannot write its lock in $out; set CPPL_NATIVE_SOURCE_DIR to a writable directory" >&2
    fi
    exit 1
fi
trap 'rmdir "$out/.native-source-lock"' EXIT
trap 'exit 130' INT
trap 'exit 143' TERM
rm -f "$out/source-fragment-passed" "$out"/Native*Input.audit
. "$root/tools/formal/rocq-env.sh"
coqc=$COQC
bash tools/formal/check_native_inventory.sh "$root"
bash tools/formal/verify_native_kernel_host.sh "$out/NativeFactRowsInput.v"
bash tools/formal/capture_native_sources.sh source "$root" "$out/NativeSourceInput.v"
bash tools/formal/capture_native_sources.sh storage "$root" "$out/NativeStorageInput.v"
bash tools/formal/capture_native_sources.sh layout "$root" "$out/NativeLayoutInput.v"
bash tools/formal/capture_native_sources.sh induction "$root" "$out/NativeInductionInput.v"
bash tools/formal/capture_native_sources.sh builder "$root" "$out/NativeBuilderInput.v"
bash tools/formal/capture_native_sources.sh certificate "$root" "$out/NativeCertificateInput.v"
bash tools/formal/capture_native_sources.sh substitution "$root" "$out/NativeSubstitutionInput.v"
bash tools/formal/capture_native_sources.sh frames "$root" "$out/NativeCheckerFrameInput.v"
bash tools/formal/capture_native_sources.sh typing "$root" "$out/NativeTypingInput.v"
# Generated proofs participate in the same dependency graph and cache as the
# model. All original capture and exact assumption-count checks still run.
COQC="$coqc" bash tools/formal/check.sh "$out" --native-inputs
(
    cd "$out"
    local_modules=0
    local_closed=0
    audit_input() {
        local module=$1 required=$2 expected closed
        cat "$module.out" "$module.err" > "$module.audit"
        expected=$(grep -c '^Print Assumptions ' "$module.v")
        closed=$(grep -c '^Closed under the global context$' "$module.audit" || true)
        if [[ $expected != "$required" || $closed != "$expected" ]]; then
            echo "$module assumption audit failed ($closed/$expected closed; expected $required); see $out/$module.audit" >&2
            sed -n '1,60p' "$module.audit" >&2
            exit 1
        fi
        local_modules=$((local_modules + 1))
        local_closed=$((local_closed + closed))
    }
    audit_input NativeSourceInput 30
    audit_input NativeFactRowsInput 6
    audit_input NativeStorageInput 8
    audit_input NativeLayoutInput 17
    audit_input NativeInductionInput 7
    audit_input NativeBuilderInput 71
    audit_input NativeCertificateInput 9
    audit_input NativeSubstitutionInput 6
    audit_input NativeCheckerFrameInput 58
    audit_input NativeTypingRowsInput 3
    audit_input NativeTypingInput 16
    echo "Native Rocq assumption audit: $local_closed closed in $local_modules modules; details: $out/Native*Input.audit"
)
# Detect ordinary source drift during the run, without treating this as a
# proof of filesystem integrity or an adversarial host threat model.
bash tools/formal/capture_native_sources.sh source "$root" "$out/NativeSourceInput.after.v"
bash tools/formal/native_octets.sh "$root" > "$out/NativeSourceOctets.after.v"
cmp "$out/NativeSourceOctets.v" "$out/NativeSourceOctets.after.v"
cmp "$out/NativeSourceInput.v" "$out/NativeSourceInput.after.v"
bash tools/formal/check_native_inventory.sh "$root"
bash tools/formal/capture_native_sources.sh storage "$root" "$out/NativeStorageInput.after.v"
cmp "$out/NativeStorageInput.v" "$out/NativeStorageInput.after.v"
bash tools/formal/capture_native_sources.sh layout "$root" "$out/NativeLayoutInput.after.v"
cmp "$out/NativeLayoutInput.v" "$out/NativeLayoutInput.after.v"
bash tools/formal/capture_native_sources.sh induction "$root" "$out/NativeInductionInput.after.v"
cmp "$out/NativeInductionInput.v" "$out/NativeInductionInput.after.v"
rm "$out/NativeInductionInput.after.v"
bash tools/formal/capture_native_sources.sh builder "$root" "$out/NativeBuilderInput.after.v"
cmp "$out/NativeBuilderInput.v" "$out/NativeBuilderInput.after.v"
bash tools/formal/capture_native_sources.sh certificate "$root" "$out/NativeCertificateInput.after.v"
cmp "$out/NativeCertificateInput.v" "$out/NativeCertificateInput.after.v"
rm "$out/NativeCertificateInput.after.v"
bash tools/formal/capture_native_sources.sh substitution "$root" "$out/NativeSubstitutionInput.after.v"
cmp "$out/NativeSubstitutionInput.v" "$out/NativeSubstitutionInput.after.v"
rm "$out/NativeSubstitutionInput.after.v"
bash tools/formal/capture_native_sources.sh frames "$root" "$out/NativeCheckerFrameInput.after.v"
cmp "$out/NativeCheckerFrameInput.v" "$out/NativeCheckerFrameInput.after.v"
rm "$out/NativeCheckerFrameInput.after.v"
bash tools/formal/capture_native_sources.sh typing "$root" "$out/NativeTypingInput.after.v"
cmp "$out/NativeTypingInput.v" "$out/NativeTypingInput.after.v"
rm "$out/NativeTypingInput.after.v"
rm "$out/NativeBuilderInput.after.v" "$out/NativeLayoutInput.after.v" "$out/NativeSourceInput.after.v" "$out/NativeStorageInput.after.v"
printf '%s\n' 'M7 PARTIAL: pinned fragments and restricted Builder/certificate/substitution/checker-frame operational semantics checked; full C++ and native kernel refinement remain open' > "$out/source-fragment-passed"
cat "$out/source-fragment-passed"
