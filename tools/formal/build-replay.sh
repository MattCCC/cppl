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
find=${OCAMLFIND:-ocamlfind}
command -v "$find" >/dev/null
"$root/tools/formal/check.sh" "$work/model"
. "$root/tools/formal/extract-checkers.sh"
extract_replay "$work" "$output"
