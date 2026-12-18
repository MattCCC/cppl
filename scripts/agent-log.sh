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
if [ "$status" -ne 0 ]; then
    LC_ALL=C awk '/error:|FAILED|Error|^FAIL|\*\*\*Failed/ && n++<8 {print substr($0,1,240)}' "$log"
    tail -n 6 "$log" | cut -c1-240
else
    grep -E 'tests passed|Total Test time|^-- Agent|^ok:|^REVIEW' "$log" | tail -n 8 | cut -c1-240
fi
exit "$status"
