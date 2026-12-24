#!/usr/bin/env bash
# SPEC: DECLCOVER-031, STDOBL-043
#
# Functions and variables with the names of functions the compiler knows, each
# under a symbol of its own, and the library's functions declared again: both
# units are accepted, and each program runs as its contracts say, in every
# standard and at every level of optimization. The refused programs are in
# negative/taken_symbols.sh.
set -euo pipefail
CPPL="$1"
FIXTURES="$2"
WORK="$3"
mkdir -p "$WORK"
run=$(mktemp -d "$WORK/own-symbols.XXXXXX")

for fixture in own_symbols library_symbols; do
    for standard in c++17 c++20 c++23 c++26; do
        for level in -O0 -O2; do
            program="$run/$fixture-$standard$level"
            if ! "$CPPL" "-std=$standard" "$level" "$FIXTURES/$fixture.cpp" -o "$program" > "$program.log" 2>&1; then
                echo "$fixture is refused under $standard at $level" >&2
                head -c 20000 "$program.log" >&2
                exit 1
            fi
            status=0
            "$program" > "$program.out" || status=$?
            [ "$status" -eq 0 ] || { echo "$fixture ends with $status under $standard at $level" >&2; exit 1; }
        done
    done
done
