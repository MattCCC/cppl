#!/usr/bin/env bash
# Proof evidence, checked again by the kernel alone (SPEC.md FFI-003, TRUST.md
# "Independent rechecking").
#
# For every fixture: a unit the compiler verifies leaves evidence cppl-recheck
# accepts, the same bytes on every compile; a unit it refuses leaves none, not
# even a file an earlier compile wrote. Then evidence the compiler wrote is
# tampered with, and the tampering is rejected: by the reader when the bytes are
# no longer a document of this format and version, by the kernel when they are.
set -euo pipefail

CPPL="$1"
FIXTURES="$2"
WORK="$3"
RECHECK="$4"

mkdir -p "$WORK"
run=$(mktemp -d "$WORK/proof-evidence.XXXXXX")

fail() {
    echo "$*" >&2
    exit 1
}

verified=0
refused=0
proven=0
index=0
for fixture in "$FIXTURES"/*.cpp "$FIXTURES"/subset/*.cpp "$FIXTURES"/v1_sweep/*.cpp \
    "$FIXTURES"/cross_feature/*.cpp "$FIXTURES"/negative/*.cpp; do
    index=$((index + 1))
    evidence="$run/$index.evidence"
    printf 'stale evidence of an earlier compile\n' > "$evidence"
    if "$CPPL" -std=c++20 -fsyntax-only "$fixture" --cppl-emit-evidence="$evidence" > "$run/$index.log" 2>&1; then
        [ -f "$evidence" ] || fail "$fixture verified and left no evidence"
        "$RECHECK" "$evidence" > "$run/$index.recheck" 2>&1 ||
            fail "the evidence of $fixture was not accepted again: $(cat "$run/$index.recheck")"
        summary=$(tail -n 1 "$run/$index.recheck")
        case "$summary" in
            "cppl-recheck: "*" proven, "*" trusted, 0 rejected of "*) ;;
            *) fail "the recheck of $fixture ended '$summary'" ;;
        esac
        proven=$((proven + $(echo "$summary" | sed -E 's/^cppl-recheck: ([0-9]+) proven.*/\1/')))
        verified=$((verified + 1))

        # Deterministic: another compile of the unit, of another kind, writes
        # the same bytes.
        "$CPPL" -std=c++20 -c "$fixture" -o "$run/$index.o" --cppl-emit-evidence="$run/$index.again" \
            > /dev/null 2>&1 || fail "$fixture verified once and not again"
        cmp -s "$evidence" "$run/$index.again" || fail "two compiles of $fixture wrote different evidence"
    else
        [ ! -e "$evidence" ] || fail "$fixture was refused and evidence remains at $evidence"
        refused=$((refused + 1))
    fi
done

# The fixtures exercise the format, not a handful of units: these only grow.
[ "$verified" -ge 100 ] || fail "only $verified fixtures verified"
[ "$refused" -ge 300 ] || fail "only $refused fixtures were refused"
[ "$proven" -ge 1000 ] || fail "only $proven obligations were proven again"

# A unit with no C++L in it has nothing to verify, and its evidence says so.
"$CPPL" -std=c++20 -fsyntax-only "$FIXTURES/hello.cpp" --cppl-emit-evidence="$run/hello.evidence"
"$RECHECK" "$run/hello.evidence" | grep -q '^cppl-recheck: 0 proven, 0 trusted, 0 rejected of 0 obligations' ||
    fail "the evidence of a unit without C++L is not empty"

# Evidence is written for exactly one unit.
if "$CPPL" -std=c++20 -fsyntax-only "$FIXTURES/hello.cpp" "$FIXTURES/induction.cpp" \
    --cppl-emit-evidence="$run/two.evidence" 2> "$run/two.err"; then
    fail "evidence was written for two units at once"
fi
grep -q "records the proof evidence of one translation unit" "$run/two.err" || fail "$(cat "$run/two.err")"

# Rejected: exits 1 and says why, with the kernel's reason when it is the kernel.
rejects() {
    local evidence="$1" expected="$2" status=0
    "$RECHECK" "$evidence" > "$evidence.out" 2>&1 || status=$?
    [ "$status" -eq 1 ] || fail "cppl-recheck exited $status, not 1, on $evidence: $(cat "$evidence.out")"
    grep -Eq "$expected" "$evidence.out" || fail "cppl-recheck did not say '$expected': $(cat "$evidence.out")"
}

induction="$run/induction.evidence"
"$CPPL" -std=c++20 -fsyntax-only "$FIXTURES/induction.cpp" --cppl-emit-evidence="$induction"

# A changed literal: the goal of add_zero says x + 1 = x, which its proof does not prove.
sed '/ 8:add_zero /s/(lit 32 u 0)) (var 0))) (premises)/(lit 32 u 1)) (var 0))) (premises)/' "$induction" \
    > "$run/literal.evidence"
! cmp -s "$induction" "$run/literal.evidence" || fail "the literal to change was not found"
rejects "$run/literal.evidence" "^REJECTED obligation [0-9a-f]+: law proposition 'add_zero'"
grep -q " 1 rejected of " "$run/literal.evidence.out" || fail "more than the changed obligation was rejected"

# Swapped hypotheses: bound_after_identity uses its two trusted premises the other way round.
closure="$run/trust_closure.evidence"
"$CPPL" -std=c++20 -fsyntax-only "$FIXTURES/trust_closure.cpp" --cppl-emit-evidence="$closure"
"$RECHECK" "$closure" > "$closure.out"
grep -q "^PROVEN obligation [0-9a-f]*: law proposition 'bound_after_identity' .*, relative to trusted 'sensor_identity', 'device_bound'$" \
    "$closure.out" || fail "the trusted premises are not named: $(cat "$closure.out")"
grep -q "^TRUSTED obligation [0-9a-f]*: law proposition 'device_bound'" "$closure.out" ||
    fail "an explicit assumption is not reported TRUSTED: $(cat "$closure.out")"
sed '/ 20:bound_after_identity /{s/(hyp 2)/(hyp swapped)/;s/(hyp 1)/(hyp 2)/;s/(hyp swapped)/(hyp 1)/}' "$closure" \
    > "$run/swapped.evidence"
! cmp -s "$closure" "$run/swapped.evidence" || fail "the hypotheses to swap were not found"
rejects "$run/swapped.evidence" "^REJECTED obligation [0-9a-f]+: law proposition 'bound_after_identity'"

# A proof of one law instance has no obligation, but it is a claim the kernel checked, so it is rechecked.
grep -q "^PROVEN obligation proof:identity_at_three: proof of a law instance 'identity_at_three' .*, relative to trusted 'sensor_identity'$" \
    "$closure.out" || fail "the proof of a law instance is not rechecked: $(cat "$closure.out")"
sed '/ 23:proof:identity_at_three /s/(lit 32 u 3)) (premises/(lit 32 u 4)) (premises/' "$closure" \
    > "$run/instance.evidence"
! cmp -s "$closure" "$run/instance.evidence" || fail "the law instance's claim to change was not found"
rejects "$run/instance.evidence" "^REJECTED obligation proof:identity_at_three: proof of a law instance"

# A truncated file, another format version, another kernel: refused unread.
head -c "$(($(wc -c < "$induction") / 2))" "$induction" > "$run/truncated.evidence"
rejects "$run/truncated.evidence" "rejected: .* is not proof evidence this rechecker reads"
sed '1s/^(cppl-evidence 1$/(cppl-evidence 2/' "$induction" > "$run/version.evidence"
rejects "$run/version.evidence" "evidence format version 2 is not version 1"
sed '2s/:cppl-kernel-/:cppl-kerneX-/' "$induction" > "$run/kernel.evidence"
rejects "$run/kernel.evidence" "rejected: the evidence was accepted by kernel 'cppl-kerneX-"

# A file larger than any document is refused without being read whole.
head -c 67108865 /dev/zero > "$run/oversized.evidence"
rejects "$run/oversized.evidence" "larger than 67108864 bytes"

echo "$verified units left evidence the kernel accepted again ($proven obligations), $refused left none," \
    "and tampered evidence was rejected"
