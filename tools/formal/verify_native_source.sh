#!/usr/bin/env bash
# This gate proves only the admitted source fragment, not M7 as a whole.
# No LLVM-SMT translator, solver, BRiCk, or extraction is used by this gate.
set -euo pipefail
root=$(cd "$(dirname "${BASH_SOURCE[0]}")/../.." && pwd)
cd "$root"
out=${CPPL_NATIVE_SOURCE_DIR:-"$root/build/formal-native-source"}
mkdir -p "$out"
out=$(cd "$out" && pwd)
rm -f "$out/source-fragment-passed"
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
COQC="$coqc" bash tools/formal/check.sh "$out"
(
    cd "$out"
    rm -f NativeSourceInput.vo NativeSourceInput.vos NativeSourceInput.vok NativeSourceInput.glob
    "$coqc" -Q . CppL NativeSourceInput.v > NativeSourceInput.audit 2>&1
    cat NativeSourceInput.audit
    expected=$(grep -c '^Print Assumptions ' NativeSourceInput.v)
    closed=$(grep -c '^Closed under the global context$' NativeSourceInput.audit || true)
    [ "$expected" = 20 ] && [ "$closed" = "$expected" ] || { echo 'source certificate assumption audit failed' >&2; exit 1; }
    rm -f NativeFactRowsInput.vo NativeFactRowsInput.vos NativeFactRowsInput.vok NativeFactRowsInput.glob
    "$coqc" -Q . CppL NativeFactRowsInput.v > NativeFactRowsInput.audit 2>&1
    cat NativeFactRowsInput.audit
    expected=$(grep -c '^Print Assumptions ' NativeFactRowsInput.v)
    closed=$(grep -c '^Closed under the global context$' NativeFactRowsInput.audit || true)
    [ "$expected" = 6 ] && [ "$closed" = "$expected" ] || { echo 'native fact capture audit failed' >&2; exit 1; }
    rm -f NativeStorageInput.vo NativeStorageInput.vos NativeStorageInput.vok NativeStorageInput.glob
    "$coqc" -Q . CppL NativeStorageInput.v > NativeStorageInput.audit 2>&1
    cat NativeStorageInput.audit
    expected=$(grep -c '^Print Assumptions ' NativeStorageInput.v)
    closed=$(grep -c '^Closed under the global context$' NativeStorageInput.audit || true)
    [ "$expected" = 4 ] && [ "$closed" = "$expected" ] || { echo 'native storage source audit failed' >&2; exit 1; }
    rm -f NativeLayoutInput.vo NativeLayoutInput.vos NativeLayoutInput.vok NativeLayoutInput.glob
    "$coqc" -Q . CppL NativeLayoutInput.v > NativeLayoutInput.audit 2>&1
    cat NativeLayoutInput.audit
    expected=$(grep -c '^Print Assumptions ' NativeLayoutInput.v)
    closed=$(grep -c '^Closed under the global context$' NativeLayoutInput.audit || true)
    [ "$expected" = 17 ] && [ "$closed" = "$expected" ] || { echo 'native layout source audit failed' >&2; exit 1; }
    rm -f NativeBuilderInput.vo NativeBuilderInput.vos NativeBuilderInput.vok NativeBuilderInput.glob
    "$coqc" -Q . CppL NativeBuilderInput.v > NativeBuilderInput.audit 2>&1
    cat NativeBuilderInput.audit
    expected=$(grep -c '^Print Assumptions ' NativeBuilderInput.v)
    closed=$(grep -c '^Closed under the global context$' NativeBuilderInput.audit || true)
    [ "$expected" = 32 ] && [ "$closed" = "$expected" ] || { echo 'native Builder fragment execution audit failed' >&2; exit 1; }
    rm -f NativeCertificateInput.vo NativeCertificateInput.vos NativeCertificateInput.vok NativeCertificateInput.glob
    "$coqc" -Q . CppL NativeCertificateInput.v > NativeCertificateInput.audit 2>&1
    cat NativeCertificateInput.audit
    expected=$(grep -c '^Print Assumptions ' NativeCertificateInput.v)
    closed=$(grep -c '^Closed under the global context$' NativeCertificateInput.audit || true)
    [ "$expected" = 7 ] && [ "$closed" = "$expected" ] || { echo 'native certificate source execution audit failed' >&2; exit 1; }
    rm -f NativeSubstitutionInput.vo NativeSubstitutionInput.vos NativeSubstitutionInput.vok NativeSubstitutionInput.glob
    "$coqc" -Q . CppL NativeSubstitutionInput.v > NativeSubstitutionInput.audit 2>&1
    cat NativeSubstitutionInput.audit
    expected=$(grep -c '^Print Assumptions ' NativeSubstitutionInput.v)
    closed=$(grep -c '^Closed under the global context$' NativeSubstitutionInput.audit || true)
    [ "$expected" = 4 ] && [ "$closed" = "$expected" ] || { echo 'native substitution source execution audit failed' >&2; exit 1; }
    rm -f NativeCheckerFrameInput.vo NativeCheckerFrameInput.vos NativeCheckerFrameInput.vok NativeCheckerFrameInput.glob
    "$coqc" -Q . CppL NativeCheckerFrameInput.v > NativeCheckerFrameInput.audit 2>&1
    cat NativeCheckerFrameInput.audit
    expected=$(grep -c '^Print Assumptions ' NativeCheckerFrameInput.v)
    closed=$(grep -c '^Closed under the global context$' NativeCheckerFrameInput.audit || true)
    [ "$expected" = 10 ] && [ "$closed" = "$expected" ] || { echo 'native checker frame source audit failed' >&2; exit 1; }
    rm -f NativeTypingRowsInput.vo NativeTypingRowsInput.vos NativeTypingRowsInput.vok NativeTypingRowsInput.glob
    "$coqc" -Q . CppL NativeTypingRowsInput.v > NativeTypingRowsInput.audit 2>&1
    cat NativeTypingRowsInput.audit
    expected=$(grep -c '^Print Assumptions ' NativeTypingRowsInput.v)
    closed=$(grep -c '^Closed under the global context$' NativeTypingRowsInput.audit || true)
    [ "$expected" = 2 ] && [ "$closed" = "$expected" ] || { echo 'native typing result audit failed' >&2; exit 1; }
    rm -f NativeTypingInput.vo NativeTypingInput.vos NativeTypingInput.vok NativeTypingInput.glob
    "$coqc" -Q . CppL NativeTypingInput.v > NativeTypingInput.audit 2>&1
    cat NativeTypingInput.audit
    expected=$(grep -c '^Print Assumptions ' NativeTypingInput.v)
    closed=$(grep -c '^Closed under the global context$' NativeTypingInput.audit || true)
    [ "$expected" = 15 ] && [ "$closed" = "$expected" ] || { echo 'native typing source audit failed' >&2; exit 1; }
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
