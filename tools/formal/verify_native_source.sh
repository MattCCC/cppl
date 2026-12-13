#!/usr/bin/env bash
# This gate proves only the admitted source fragment, not M7 as a whole.
# No LLVM-SMT translator, solver, BRiCk, or extraction is used by this gate.
set -euo pipefail
root=$(cd "$(dirname "${BASH_SOURCE[0]}")/../.." && pwd)
cd "$root"
out=${CPPL_NATIVE_SOURCE_DIR:-"$root/build/formal-native-source"}
mkdir -p "$out"
out=$(cd "$out" && pwd)
mkdir "$out/.native-source-lock" 2>/dev/null || { echo "native source gate already running: $out" >&2; exit 1; }
trap 'rmdir "$out/.native-source-lock"' EXIT
trap 'exit 130' INT
trap 'exit 143' TERM
rm -f "$out/source-fragment-passed" "$out"/Native*Input.audit
coqc=${COQC:-coqc}
# Resolve relative compiler paths before changing the working directory.
coqc=$(command -v "$coqc") || { echo 'coqc not found' >&2; exit 1; }
case "$coqc" in /*) ;; *) coqc="$PWD/$coqc" ;; esac
bash tools/formal/check_native_inventory.sh "$root"
bash tools/formal/verify_native_kernel_host.sh "$out/NativeFactRowsInput.v"
bash tools/formal/capture_native_sources.sh source "$root" "$out/NativeSourceInput.v"
bash tools/formal/capture_native_sources.sh storage "$root" "$out/NativeStorageInput.v"
bash tools/formal/capture_native_sources.sh layout "$root" "$out/NativeLayoutInput.v"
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
    audit_input() {
        local module=$1 required=$2 expected closed
        cat "$module.out" "$module.err" > "$module.audit"
        cat "$module.audit"
        expected=$(grep -c '^Print Assumptions ' "$module.v")
        closed=$(grep -c '^Closed under the global context$' "$module.audit" || true)
        [[ $expected == "$required" && $closed == "$expected" ]] || { echo "$module assumption audit failed" >&2; exit 1; }
    }
    audit_input NativeSourceInput 20
    audit_input NativeFactRowsInput 6
    audit_input NativeStorageInput 4
    audit_input NativeLayoutInput 17
    audit_input NativeBuilderInput 32
    audit_input NativeCertificateInput 7
    audit_input NativeSubstitutionInput 4
    audit_input NativeCheckerFrameInput 10
    audit_input NativeTypingRowsInput 2
    audit_input NativeTypingInput 15
)
# Detect ordinary source drift during the run, without treating this as a
# proof of filesystem integrity or an adversarial host threat model.
bash tools/formal/capture_native_sources.sh source "$root" "$out/NativeSourceInput.after.v"
cmp "$out/NativeSourceInput.v" "$out/NativeSourceInput.after.v"
bash tools/formal/check_native_inventory.sh "$root"
bash tools/formal/capture_native_sources.sh storage "$root" "$out/NativeStorageInput.after.v"
cmp "$out/NativeStorageInput.v" "$out/NativeStorageInput.after.v"
bash tools/formal/capture_native_sources.sh layout "$root" "$out/NativeLayoutInput.after.v"
cmp "$out/NativeLayoutInput.v" "$out/NativeLayoutInput.after.v"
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
