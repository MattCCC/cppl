#!/usr/bin/env bash
# SOUND-002. Only the reference determines which keys reach the plain binary.
set -euo pipefail
cd "$(dirname "${BASH_SOURCE[0]}")/semantics/native"
header=$'# semantic-reference 1\tsuite=example'
first=$'F\tread\t1\t2\t3'
second=$'S\tcopy\t-1\t2\t0'
reference() {
    printf '%s\n' "$header" "$first"$'\tvalue:1' $'F\tother\t1\t2\t3\tvalue:3|undefined' \
        $'H\tbad\t0\t0\t0\tundefined' "$second"$'\tvalue:0|raise:allocation'
}
trace() { printf '%s\n' '# semantic-trace 1' "$@"; }
test "$(reference | awk -v suite=example -f defined.awk)" = "$first"$'\n'"$second"
ok="$first"$'\tvalue:1'
sweep="$second"$'\tvalue:0;raise:allocation'
check() {
    reference | awk -v suite=example -v trace=<(trace "$@") -f defined.awk
}
test "$(check "$ok" "$sweep")" = $'plain\texample\tstates=2\tub-possible=2\trefused-allocations=1'
refuse() {
    if check "$@" >/dev/null 2>&1; then
        echo 'invalid plain trace accepted' >&2
        exit 1
    fi
}
refuse "$ok"
refuse "$sweep" "$ok"
refuse "$ok" "$sweep" "$ok"
refuse "$ok" "$second"$'\tvalue:0'
refuse "$ok" "$second"$'\tvalue:0;undefined'
refuse "$first"$'\tvalue:2' "$sweep"
refuse "$ok;value:1" "$sweep"
for result in 'undefined' 'undefined|bad' 'value:1||undefined' ''; do
    if printf '%s\n' "$header" "$first"$'\t'"$result" | awk -v suite=example -f defined.awk >/dev/null 2>&1; then
        echo 'accepted an empty or malformed defined domain' >&2
        exit 1
    fi
done
