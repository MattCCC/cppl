#!/usr/bin/env bash
# The trust report reaches its stream whole before the C++ compiler runs.
#
# The report is written to a buffered stdout and the compiler, a child sharing
# the process's streams, writes its diagnostics to stderr itself. A report
# longer than the buffer was written in two parts, the first when the buffer
# filled and the rest at exit, and a log taking both streams got the
# compiler's warning in the middle of a report line, which then no longer
# read as what it states.
set -euo pipefail

CPPL="$1"
FIXTURES="$2"
WORK="$3"

mkdir -p "$WORK"
run=$(mktemp -d "$WORK/report-streams.XXXXXX")

# Enough verified functions that the report is longer than any stdio buffer,
# and a variable the compiler warns of after the report is written.
source="$run/long_report.cpp"
{
    for n in $(seq 1 160); do
        printf 'verified unsigned step_%s(unsigned x)\n    expects (x < 100u)\n    ensures (result == x + 1u)\n{\n    return x + 1u;\n}\n\n' "$n"
    done
    printf 'int main() {\n    int unused = 0;\n    return static_cast<int>(step_1(0u)) - 1;\n}\n'
} > "$source"

log="$run/combined.log"
"$CPPL" -std=c++20 -Wunused-variable --cppl-trust-report "$source" -o "$run/out" > "$log" 2>&1

report_end=$(grep -n -m 1 -E '^C\+\+ mode: +c\+\+20$' "$log" | cut -d: -f1)
warning=$(grep -n -m 1 -F 'warning: unused variable' "$log" | cut -d: -f1)
if [ -z "$report_end" ] || [ -z "$warning" ]; then
    echo "the report's last line or the compiler's warning is missing" >&2
    cat "$log" >&2
    exit 1
fi
if [ "$warning" -le "$report_end" ]; then
    echo "the compiler's warning was written inside the trust report" >&2
    cat "$log" >&2
    exit 1
fi
grep -Eq '^Function contracts proven: +160$' "$log"
grep -Eq '^Contracts holding vacuously: 0$' "$log"
if [ "$(grep -c -E '^  contract of step_[0-9]+ \(' "$log")" -ne 160 ]; then
    echo "a contract line of the report was split" >&2
    cat "$log" >&2
    exit 1
fi
"$run/out"

echo 'the trust report is written whole before the compiler runs'
