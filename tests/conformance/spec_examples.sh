#!/usr/bin/env bash
# Compile the Annex O examples from the normative source, including the
# counterexamples. A syntax error or missing interface is never a substitute
# for a refusal on the intended obligation.
# SPEC: BOUNDARYEX-001, BOUNDARYEX-002, BOUNDARYEX-003, BOUNDARYEX-004
# SPEC: BOUNDARYEX-005, BOUNDARYEX-006, BOUNDARYEX-007, BOUNDARYEX-008
# SPEC: BOUNDARYEX-009, BOUNDARYEX-010, BOUNDARYEX-011, BOUNDARYEX-012, BOUNDARYEX-013
set -euo pipefail

compiler=$1
work=$3
awk -v dir="$work" '
/^## O\.[0-9]+ / {
    if (pending || block || $2 != "O." ++count) exit 1
    pending = 1
    next
}
pending && /^```cpp$/ { pending = 0; block = 1; out = dir "/" count ".cpp"; next }
block && /^```$/ { block = 0; close(out); next }
block { print > out }
END { if (pending || block || count != 15) exit 1 }
' "$2"

for number in {1..15}; do
    case "$number" in
        3) expected="return path 'write path 1' does not satisfy its contract" ;;
        4) expected="return path 'observe path 1' does not satisfy its contract" ;;
        5) expected="requires 'readable(p)'" ;;
        6) expected="not shown to satisfy refinement type 'Positive'" ;;
        7) expected="override 'Derived::f' requires more than 'Base::f'" ;;
        12) expected="return path 'use_device path 1' does not satisfy its contract" ;;
        *) expected="" ;;
    esac
    output="$work/$number.o"
    if "$compiler" -std=c++20 -c "$work/$number.cpp" -o "$output" > "$work/log" 2>&1; then
        if [[ -z "$expected" && -s "$output" ]]; then continue; fi
    elif [[ -n "$expected" && ! -e "$output" ]] && grep -F "$expected" "$work/log"; then
        continue
    fi
    echo "Unexpected result for Annex O.$number" >&2
    cat "$work/log" >&2
    exit 1
done
