#!/bin/sh
# Build and audit the existing formal core, then extract the independent checker.
# Neither the native kernel nor an evidence producer participates in acceptance.
set -eu
[ "$#" -eq 2 ] || { echo 'usage: build-replay.sh <work-dir> <checker-output>' >&2; exit 2; }
root=$(CDPATH= cd -- "$(dirname -- "$0")/../.." && pwd)
mkdir -p "$1" "$(dirname -- "$2")"
work=$(CDPATH= cd -- "$1" && pwd)
output=$(CDPATH= cd -- "$(dirname -- "$2")" && pwd)/$(basename -- "$2")
# A failed or interrupted build must not leave a stale checker as a fresh result.
rm -f "$output" "$output.tmp"
trap 'rm -f "$output.tmp"' EXIT HUP INT TERM
. "$root/tools/formal/rocq-env.sh"
coqc=$COQC
find=${OCAMLFIND:-ocamlfind}
command -v "$find" >/dev/null
"$root/tools/formal/check.sh" "$work/model"
cp "$root/tools/formal/ReplayAudit.v" "$root/tools/formal/ExtractReplay.v" \
   "$root/tools/formal/replay_driver.ml" "$root/tools/formal/replay_limits.ml" "$work/"
cd "$work"
"$coqc" -q -Q "$work/model" CppL ReplayAudit.v > replay-audit.txt
expected=$(grep -c '^Print Assumptions ' ReplayAudit.v)
actual=$(grep -c '^Closed under the global context$' replay-audit.txt || true)
[ "$actual" = "$expected" ] || { cat replay-audit.txt >&2; echo 'replay audit not closed' >&2; exit 1; }
# Always extract from the exact audited model, never use checked-in generated code.
rm -f cppl_checker.ml cppl_checker.mli replay_arithmetic.ml replay_arithmetic.mli
"$coqc" -q -Q "$work/model" CppL ExtractReplay.v
"$find" ocamlopt -package zarith -linkpkg replay_arithmetic.mli replay_arithmetic.ml \
    replay_limits.ml cppl_checker.mli cppl_checker.ml replay_driver.ml -o "$output.tmp"
mv "$output.tmp" "$output"
printf '%s\n' "M5: extracted checker built; $actual replay theorems audited"
