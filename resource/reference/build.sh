#!/bin/sh
# Build the reference resource checker (TRUST.md TCB-RES-005) from the audited
# Rocq model: formal/rocq/ResourceReference.v, extracted to OCaml and linked
# with a reader of the record's text. No checked-in generated code is used.
#
# MODEL-DIR is a build directory of tools/formal/check.sh. The modules the
# checker needs are compiled there, or found compiled, by that script, and
# their assumption audit (AuditResourceReference) must be closed.
set -eu
[ "$#" -eq 3 ] || { echo 'usage: build.sh <work-dir> <checker-output> <model-dir>' >&2; exit 2; }
root=$(CDPATH= cd -- "$(dirname -- "$0")/../.." && pwd)
mkdir -p "$1" "$(dirname -- "$2")" "$3"
work=$(CDPATH= cd -- "$1" && pwd)
model=$(CDPATH= cd -- "$3" && pwd)
output=$(CDPATH= cd -- "$(dirname -- "$2")" && pwd)/$(basename -- "$2")
# A failed or interrupted build must not leave a stale checker as a fresh result.
rm -f "$output" "$output.tmp"
trap 'rm -f "$output.tmp"' EXIT HUP INT TERM
. "$root/tools/formal/rocq-env.sh"
find=$(command -v "${OCAMLFIND:-ocamlfind}") || { echo 'Missing ocamlfind' >&2; exit 1; }
case "$find" in /*) ;; *) find="$PWD/$find" ;; esac
"$root/tools/formal/check.sh" "$model" --module AuditResourceReference
expected=$(grep -c '^Print Assumptions ' "$root/formal/rocq/AuditResourceReference.v")
actual=$(grep -c '^Closed under the global context$' "$model/AuditResourceReference.out" || true)
if [ "$actual" != "$expected" ] || grep -q '^Axioms:' "$model/AuditResourceReference.out"; then
    echo "reference audit not closed: $actual of $expected" >&2
    exit 1
fi
cp "$root/resource/reference/ExtractResourceReference.v" "$root/resource/reference/reference_driver.ml" \
   "$root/tools/formal/replay_limits.ml" "$work/"
cd "$work"
rm -f cppl_resource_reference.ml cppl_resource_reference.mli replay_arithmetic.ml replay_arithmetic.mli
"$COQC" -q -Q "$model" CppL ExtractResourceReference.v
"$find" ocamlopt -package zarith -linkpkg replay_arithmetic.mli replay_arithmetic.ml replay_limits.ml \
    cppl_resource_reference.mli cppl_resource_reference.ml reference_driver.ml -o "$output.tmp"
mv "$output.tmp" "$output"
printf '%s\n' "reference resource checker built; $actual theorems audited"
