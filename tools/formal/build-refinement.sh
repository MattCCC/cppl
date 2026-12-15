#!/bin/sh
# Build from the same audited Rocq model used by the existing formal gate.
# Neither an evidence producer nor a pre-generated checker may supply code.
set -eu
# MODEL-DIR may hold a build of the model already; it is checked again here.
[ "$#" -eq 2 ] || [ "$#" -eq 3 ] || { echo 'usage: build-refinement.sh <work-dir> <checker-output> [<model-dir>]' >&2; exit 2; }
root=$(CDPATH= cd -- "$(dirname -- "$0")/../.." && pwd)
mkdir -p "$1" "$(dirname -- "$2")"
work=$(CDPATH= cd -- "$1" && pwd)
mkdir -p "${3:-$work/model}"
model=$(CDPATH= cd -- "${3:-$work/model}" && pwd)
output=$(CDPATH= cd -- "$(dirname -- "$2")" && pwd)/$(basename -- "$2")
# check.sh releases its model lock before extraction. Serialize the entire
# build and publication, not just compilation of .vo files.
lock="$work/.refinement-build.lock"
mkdir "$lock" 2>/dev/null || { echo "refinement build busy: $lock" >&2; exit 1; }
trap 'rmdir "$lock"' EXIT
trap 'exit 130' INT
trap 'exit 143' HUP TERM
output_lock="$output.lock"
mkdir "$output_lock" 2>/dev/null || { echo "refinement output busy: $output_lock" >&2; exit 1; }
trap 'rm -f "$output.tmp"; rmdir "$output_lock" "$lock"' EXIT
rm -f "$output" "$output.tmp"
. "$root/tools/formal/rocq-env.sh"
find=$(command -v "${OCAMLFIND:-ocamlfind}") || { echo 'Missing ocamlfind' >&2; exit 1; }
case "$find" in /*) ;; *) find="$PWD/$find" ;; esac
"$root/tools/formal/check.sh" "$model"
cp "$root/tools/formal/ExtractRefinement.v" "$root/tools/formal/refinement_driver.ml" \
   "$root/tools/formal/replay_limits.ml" "$work/"
cd "$work"
rm -f cppl_refinement.ml cppl_refinement.mli replay_arithmetic.ml replay_arithmetic.mli
"$COQC" -q -Q "$model" CppL ExtractRefinement.v
"$find" ocamlopt -package zarith -linkpkg replay_arithmetic.mli replay_arithmetic.ml replay_limits.ml \
    cppl_refinement.mli cppl_refinement.ml refinement_driver.ml -o "$output.tmp"
"$root/tools/formal/test-refinement-transport.sh" "$output.tmp"
mv "$output.tmp" "$output"
