#!/usr/bin/env bash
# cppl-recheck --resource: a resource certificate of the memory safety profile
# checked by the independent resource checker against the evidence it binds
# (SPEC.md MEM-021; RFC 0031 MSP-048; TRUST.md 15.1).
#
# The evidence and the certificate are written here, byte for byte as their
# writers would, for a function that does nothing: no producer of
# certificates exists yet. unit_certificate_text_test covers every former and
# a certificate resting on rechecked evidence; this covers the tool: its
# usage, its report and its exit status.
set -euo pipefail

RECHECK="$1"
ROOT="$2"
WORK="$3"

export LC_ALL=C
mkdir -p "$WORK"
run=$(mktemp -d "$WORK/resource-recheck.XXXXXX")

fail() {
    echo "$*" >&2
    exit 1
}

version_of() {
    sed -nE "s/.*$1 = \"([^\"]+)\".*/\\1/p" "$2"
}

# A string as the canonical text spells it: its length in bytes, a colon, its bytes.
spelled() {
    printf '%d:%s' "${#1}" "$1"
}

kernel=$(version_of kKernelVersion "$ROOT/kernel/include/cppl/kernel/version.hpp")
core=$(version_of kFormalCoreVersion "$ROOT/kernel/include/cppl/kernel/version.hpp")
calculus=$(version_of kResourceCalculusVersion "$ROOT/resource/include/cppl/resource/version.hpp")
[ -n "$kernel" ] && [ -n "$core" ] && [ -n "$calculus" ] || fail "no version found in the sources"

printf '(cppl-evidence 1\n(kernel %s)\n(core %s)\n(definitions)\n(obligations))\n' \
    "$(spelled "$kernel")" "$(spelled "$core")" > "$run/empty.evidence"
digest=$(sha256sum "$run/empty.evidence" | cut -d' ' -f1)

empty_state='(state (chunks) (tokens) (extents) (guarded) (provenances) (null))'
# certificate <evidence digest> <operation of the function's one node>
certificate() {
    printf '(cppl-resource-certificate 1\n(binding %s %s %s %s %s)\n(imports)\n(functions\n' \
        "$(spelled "$calculus")" "$(spelled "$kernel")" "$(spelled "$core")" "$(spelled "std=c++20")" \
        "$(spelled "$1")"
    printf '(function (summary %s %s checked (logical) (ghosts) 0 0 (results) 0 0 %s (requires) (live) ' \
        "$(spelled "c:@F@nothing#")" "$(spelled "sha256:0")" "$empty_state"
    printf '(outcome %s (facts)) (none)) (logical) 0 0 0 (callees)\n(nodes\n(node %s))\n' "$empty_state" "$2"
    printf '(proofs\n(node-proof (context) %s (discharges) (none) (none)))\n(edges))))\n' "$empty_state"
}

certificate "$digest" '(return (logical) (pointers))' > "$run/nothing.certificate"

# Checked: the evidence's report, then the certificate's verdict.
"$RECHECK" "$run/empty.evidence" --resource "$run/nothing.certificate" > "$run/checked.out" 2>&1 ||
    fail "a certificate of a function that does nothing was not accepted: $(cat "$run/checked.out")"
grep -q "^cppl-recheck: 0 proven assumption-free, .* of 0 obligations" "$run/checked.out" ||
    fail "the evidence was not reported: $(cat "$run/checked.out")"
grep -q "^cppl-recheck: resource certificate '.*nothing.certificate' CHECKED of 1 functions, by $calculus\$" \
    "$run/checked.out" || fail "the certificate's verdict was not reported: $(cat "$run/checked.out")"

# Rejected: exits 1 and says why.
rejects() {
    local name="$1" expected="$2" status=0
    "$RECHECK" "$run/empty.evidence" --resource "$run/$name.certificate" > "$run/$name.out" 2>&1 || status=$?
    [ "$status" -eq 1 ] || fail "cppl-recheck exited $status, not 1, on $name: $(cat "$run/$name.out")"
    grep -Eq "$expected" "$run/$name.out" || fail "cppl-recheck did not say '$expected': $(cat "$run/$name.out")"
}

# Bound to other evidence.
certificate "$(printf '%064d' 0)" '(return (logical) (pointers))' > "$run/stale.certificate"
rejects stale "REJECTED of 1 functions, by $calculus: MEM-021"

# A function that may unwind, under a contract that does not let it.
certificate "$digest" '(unwind)' > "$run/unwinds.certificate"
rejects unwinds "REJECTED of 1 functions, by .*: function c:@F@nothing#: MEM-020"

# Not a certificate this rechecker reads: malformed, or not canonical.
printf '(cppl-resource-certificate 1\n' > "$run/truncated.certificate"
rejects truncated "rejected: '.*truncated.certificate' is not a resource certificate this rechecker reads"
sed 's/(imports)/(imports )/' "$run/nothing.certificate" > "$run/spaced.certificate"
rejects spaced "not in the canonical form"

# Usage: a certificate must be named.
status=0
"$RECHECK" "$run/empty.evidence" --resource > "$run/usage.out" 2>&1 || status=$?
[ "$status" -eq 2 ] || fail "cppl-recheck exited $status, not 2, with no certificate named"
grep -q "usage: cppl-recheck <evidence file> \[--resource <certificate file>\]" "$run/usage.out" ||
    fail "no usage was printed: $(cat "$run/usage.out")"

echo "a resource certificate is checked against the evidence it binds, and refused otherwise"
