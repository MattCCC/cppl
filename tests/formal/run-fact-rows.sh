#!/usr/bin/env bash
set -euo pipefail
[[ $# == 6 ]] || exit 2
root=$1 work=$2 generator=$3 native=$4 emitter=$5 checker=$6
mkdir -p "$work"
export CPPL_NATIVE_RECHECK="$native" CPPL_REPLAY_EMITTER="$emitter" CPPL_REFERENCE_CHECKER="$checker"
"$generator" "$work/facts"
status=0
"$root/tests/formal/compare-evidence.sh" "$work/facts.evidence" > "$work/facts.out" || status=$?
[[ $status == 1 ]] || { cat "$work/facts.out" >&2; exit 1; }
awk '/^(PROVEN|RELATIVE|TRUSTED|REJECTED) obligation / {print $1,n++} /^cppl-recheck: [0-9]+ proven assumption-free,/ {complete=1} END {if (complete) print "COMPLETE",n+0; else print "REFUSED"}' \
    "$work/facts.out" > "$work/facts.actual"
diff -u "$work/facts.expected" "$work/facts.actual"
