#!/bin/sh
# M6: canonical C++ evidence -> typed data -> independent extracted checker.
# No native proof acceptance, generated source compilation or Coq startup per input.
set -eu
if [ "$#" -ne 3 ]; then
    echo 'usage: replay.sh <evidence-file> <cppl-coq-replay> <cppl-coq-checker>' >&2
    exit 2
fi
work=$(mktemp -d "${TMPDIR:-/tmp}/cppl-coq-replay.XXXXXXXX")
trap 'rm -rf "$work"' EXIT HUP INT TERM
status=0
"$2" "$1" > "$work/evidence.wire" || status=$?
case "$status" in
    0) ;;
    3) echo 'REFUSED'; exit 1 ;;
    *) exit 2 ;;
esac
"$3" "$work/evidence.wire"
