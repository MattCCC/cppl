#!/bin/sh
# Preserve the child status and complete output even when a summary is enough.
set -eu
label=$1
shift
mkdir -p tmp/agent
log=$(mktemp "tmp/agent/$label.XXXXXXXX")
status=0
"$@" >"$log" 2>&1 || status=$?
printf '%s exit=%s log=%s\n' "$label" "$status" "$log"
case $label in
    agent-rocq*)
        if [ "$status" -ne 0 ]; then
            location=$(awk '/^File ".*\.v", line [0-9]+/ {loc=$0}
                /^Error:/ {print loc; exit}' "$log")
            if [ -n "$location" ]; then
                printf '%.240s\n' "$location"
                source=$(printf '%s\n' "$location" | sed -n 's|^File .*[/"]\([A-Za-z0-9_]*\.v\)", line .*|\1|p')
                line=$(printf '%s\n' "$location" | sed -n 's/.*", line \([0-9]*\).*/\1/p')
                if [ -f "formal/rocq/$source" ]; then
                    awk -v mode=location -v line="$line" -f scripts/rocq-declarations.awk \
                        "formal/rocq/$source" | sed 's/^/Nearby declaration: /'
                fi
                awk '/^Error:/ {show=1} show {print substr($0,1,240); if(++n==12) exit}' "$log"
                exit "$status"
            fi
        else
            grep -E 'Rocq DAG:|[Aa]udit|[Dd]ry.run|[Ss]kipp|[Aa]ffected|[Ff]ormal' "$log" | tail -n 6 | cut -c1-240
            exit 0
        fi
        ;;
esac
if [ "$status" -ne 0 ]; then
    LC_ALL=C awk '/error:|FAILED|Error|^FAIL|\*\*\*Failed/ && n++<8 {print substr($0,1,240)}' "$log"
    tail -n 6 "$log" | cut -c1-240
else
    grep -E 'tests passed|Total Test time|^-- Agent|^ok:|^REVIEW' "$log" | tail -n 8 | cut -c1-240
fi
exit "$status"
