#!/usr/bin/env bash
# Drop-in cppl-recheck for the existing proof_evidence suite: preserve its
# output and exit contract, but reject any independent verdict disagreement.
set -euo pipefail
: "${CPPL_NATIVE_RECHECK:?}" "${CPPL_REPLAY_EMITTER:?}" "${CPPL_REFERENCE_CHECKER:?}"
[[ $# == 1 ]] || exit 70
root=$(cd "$(dirname "$0")/../.." && pwd)
work=$(mktemp -d "${TMPDIR:-/tmp}/cppl-differential.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
native=0 reference=0
"$CPPL_NATIVE_RECHECK" "$1" > "$work/native.out" 2> "$work/native.err" || native=$?
"$root/tools/formal/replay.sh" "$1" "$CPPL_REPLAY_EMITTER" "$CPPL_REFERENCE_CHECKER" \
    > "$work/reference.out" 2> "$work/reference.err" || reference=$?
# The native rechecker reports the identity/diagnostic; the reference reports
# the ordered status of the same AST obligation. No metadata can hide a result.
awk '
    complete { bad=1; next }
    /^(PROVEN|RELATIVE|TRUSTED|REJECTED) obligation / { count[$1]++; print $1, n++; next }
    /^cppl-recheck: / {
        summary = "cppl-recheck: " (count["PROVEN"]+0) " proven assumption-free, " \
            (count["RELATIVE"]+0) " proven relative to trusted premises, " (count["TRUSTED"]+0) \
            " trusted, " (count["REJECTED"]+0) " rejected of " (n+0) " obligations"
        sub(/, by [^ ]+ \([^() ]+\)$/, "")
        if ($0 != summary) bad=1
        complete=1; next
    }
    { bad=1 }
    END {
        if (bad || (NR && !complete)) print "INVALID"
        else if (complete) print "COMPLETE", n+0
        else print "REFUSED"
    }
' "$work/native.out" > "$work/native.status"
# The standalone checker quotes premise names and trusted identifiers. Compare
# the ordered statuses here, and test the actual names in known-evidence.sh.
# The canonical format permits empty diagnostic IDs, but never empty premises.
sed -E -e 's/^(RELATIVE [0-9]+) ".+"$/\1/' -e 's/^(TRUSTED [0-9]+) ".*"$/\1/' \
    "$work/reference.out" > "$work/reference.status"
expected_exit=0
if grep -Eq "^(REFUSED|REJECTED )" "$work/native.status"; then expected_exit=1; fi
if [[ $native != "$expected_exit" || $native -gt 1 || $reference -gt 1 || $native != "$reference" ]] ||
    grep -Eq '^INVALID$' "$work/native.status" ||
    grep -Eq '^(RELATIVE|TRUSTED) [0-9]+$' "$work/reference.out" ||
    ! cmp -s "$work/native.status" "$work/reference.status"; then
    printf 'M5 differential disagreement on %s (native=%d, reference=%d)\n' "$1" "$native" "$reference" >&2
    diff -u "$work/native.status" "$work/reference.out" >&2 || true
    cat "$work/native.err" "$work/reference.err" >&2
    exit 70
fi
cat "$work/native.out"
cat "$work/native.err" >&2
exit "$native"
