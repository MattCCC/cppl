#!/usr/bin/env bash
# SPEC: MEM-020, MEM-021
# RFC 0031 MSP-035, MSP-036, MSP-049; TRUST.md TCB-RES-005.
#
# The reference resource checker is the program extracted from the Rocq model's
# procedure (formal/rocq/ResourceReference.v reference_check, which runs
# ResourceCheckProgram.check_program with the oracle of ResourceEvidenceOracle).
# A compile under the memory-safety profile with CPPL_CAPTURE_RESOURCE set
# records every certificate its resource checker decides, with the evidence and
# the native verdict. This test:
#
#   - compiles every memory-safety fixture under the profile and gives each
#     compile's records to the reference checker, which must read every record
#     and must accept every certificate the native checker accepted within what
#     the procedure transcribes (Checked, or Conditional on imported or asserted
#     summaries only): one disagreement fails the test, and none is waived;
#   - requires that it accepts the written-out records of tests/fixtures/
#     resource_reference, and gives it the records of tests/fixtures/negative/
#     resource_reference, each one change away from one of those: it must
#     accept none, with the exit status each one's name states, so that a
#     checker that accepts everything and one that refuses everything both
#     fail;
#   - requires that a compile without CPPL_CAPTURE_RESOURCE writes the same
#     object as one with it, and no record.
#
# This is a check of the certificates of these compiles, one by one, by the
# model's own procedure. It is not a proof that the native checker decides as
# the procedure does on any other certificate.
set -euo pipefail

CPPL="$1"
CHECKER="$2"
ROOT="$3"
WORK="$4"
FIXTURES="$ROOT/tests/fixtures/memory_safety"
POSITIVE="$ROOT/tests/fixtures/resource_reference"
NEGATIVE="$ROOT/tests/fixtures/negative/resource_reference"
mkdir -p "$WORK"
run=$(mktemp -d "$WORK/resource-reference.XXXXXX")

fail() {
    echo "$1" >&2
    exit 1
}

count() {
    grep -Ec -- "$1" "$2" || true
}

: > "$run/all.verdicts"
units=0
for fixture in "$FIXTURES"/*.cpp "$POSITIVE"/*.cpp; do
    name=$(basename "$fixture" .cpp)
    records="$run/$name.records"
    # A fixture the profile refuses fails to compile; its checks are recorded all the same.
    CPPL_CAPTURE_RESOURCE="$records" "$CPPL" -std=c++20 --cppl-profile=memory-safe -isystem "$FIXTURES/system" \
        -c "$fixture" -o "$run/$name.o" > "$run/$name.out" 2> "$run/$name.err" || true
    [[ -s "$records" ]] || continue
    units=$((units + 1))
    status=0
    "$CHECKER" "$records" > "$run/$name.verdicts" 2> "$run/$name.checker.err" || status=$?
    if [[ $status -ne 0 ]]; then
        cat "$run/$name.verdicts" "$run/$name.checker.err" >&2
        fail "the reference resource checker disagrees with the native checker on $name (exit $status)"
    fi
    sed "s/^/$name: /" "$run/$name.verdicts" >> "$run/all.verdicts"
done

records=$(count ': record [0-9]+: ' "$run/all.verdicts")
both_accept=$(count ': record [0-9]+: accepted native=checked assumptions=- ' "$run/all.verdicts")
both_refuse=$(count ': record [0-9]+: refused native=rejected ' "$run/all.verdicts")
only_native_refuses=$(count ': record [0-9]+: accepted native=rejected ' "$run/all.verdicts")
outside=$(count ': record [0-9]+: refused native=(checked|conditional) ' "$run/all.verdicts")
disagreements=$(count 'agreement=NO' "$run/all.verdicts")
echo "resource reference: $units units, $records records; both accept $both_accept, both refuse $both_refuse," \
    "native alone refuses $only_native_refuses, outside the procedure $outside, disagreements $disagreements"
[[ $disagreements -eq 0 ]] || fail "a disagreement was reported with a zero exit status"
[[ $both_accept -ge 45 ]] || fail "expected at least 45 certificates both checkers accept, found $both_accept"
[[ $records -eq $((both_accept + both_refuse + only_native_refuses + outside)) ]] ||
    fail "a record's answer is none of those counted"

# The written-out records every negative record is one change away from: the
# reference checker accepts each. A record of an older kernel or calculus is
# refused here first, so no negative record below is refused for its age.
positives=0
for good in "$POSITIVE"/*.records; do
    name=$(basename "$good" .records)
    status=0
    "$CHECKER" "$good" > "$run/positive-$name.verdicts" 2> "$run/positive-$name.err" || status=$?
    if [[ $status -ne 0 ]] ||
        ! grep -Eq '^record 1: accepted native=checked assumptions=- .* agreement=yes$' "$run/positive-$name.verdicts"; then
        cat "$run/positive-$name.verdicts" "$run/positive-$name.err" >&2
        fail "the written-out record $name is not accepted (exit $status)"
    fi
    positives=$((positives + 1))
done
[[ $positives -ge 2 ]] || fail "expected at least 2 written-out records, found $positives"

# Each written-out negative record states, in its name, the exit status it
# must have: NAME.disagreement.records (1: the native verdict accepts what the
# procedure refuses, or the record cannot be read) or NAME.agreement.records
# (0: both refuse).
[[ -d "$NEGATIVE" ]] || fail "no negative records at $NEGATIVE"
negatives=0
for bad in "$NEGATIVE"/*.records; do
    name=$(basename "$bad" .records)
    case "$name" in
        *.disagreement) expected=1 ;;
        *.agreement) expected=0 ;;
        *) fail "negative record $name names no expected answer" ;;
    esac
    status=0
    "$CHECKER" "$bad" > "$run/negative-$name.verdicts" 2> "$run/negative-$name.err" || status=$?
    if [[ $status -ne $expected ]]; then
        cat "$run/negative-$name.verdicts" "$run/negative-$name.err" >&2
        fail "negative record $name: expected exit $expected, got $status"
    fi
    if grep -Eq '^record [0-9]+: accepted ' "$run/negative-$name.verdicts"; then
        cat "$run/negative-$name.verdicts" >&2
        fail "negative record $name: the reference checker accepted it"
    fi
    if [[ $expected -eq 1 ]]; then
        grep -q 'agreement=NO' "$run/negative-$name.verdicts" || fail "negative record $name names no disagreement"
    fi
    negatives=$((negatives + 1))
done
[[ $negatives -ge 14 ]] || fail "expected at least 14 negative records, found $negatives"

# No input, and an input with no record, are refused as usage and transport errors.
status=0
"$CHECKER" > /dev/null 2>&1 || status=$?
[[ $status -eq 2 ]] || fail "no argument: expected exit 2, got $status"
: > "$run/empty.records"
status=0
"$CHECKER" "$run/empty.records" > /dev/null 2>&1 || status=$?
[[ $status -eq 2 ]] || fail "an empty input: expected exit 2, got $status"

# Recording changes nothing a compile writes, and nothing is recorded unasked.
"$CPPL" -std=c++20 --cppl-profile=memory-safe -c "$FIXTURES/covered_value.cpp" -o "$run/plain.o" \
    --cppl-emit-evidence="$run/plain.evidence" 2> "$run/plain.err" || fail "covered_value.cpp did not compile"
CPPL_CAPTURE_RESOURCE="$run/recorded.records" "$CPPL" -std=c++20 --cppl-profile=memory-safe \
    -c "$FIXTURES/covered_value.cpp" -o "$run/recorded.o" --cppl-emit-evidence="$run/recorded.evidence" \
    2> "$run/recorded.err" || fail "covered_value.cpp did not compile while recording"
cmp -s "$run/plain.o" "$run/recorded.o" || fail "recording changed the object"
cmp -s "$run/plain.evidence" "$run/recorded.evidence" || fail "recording changed the evidence"
cmp -s "$run/plain.err" "$run/recorded.err" || fail "recording changed the diagnostics"
[[ -s "$run/recorded.records" ]] || fail "no record was written when asked for"
[[ -z "$(find "$run" -name 'plain*.records')" ]] || fail "a record was written unasked"

# A record that cannot be written is a refusal, never a silent omission.
if CPPL_CAPTURE_RESOURCE="$run/no-such-directory/x.records" "$CPPL" -std=c++20 --cppl-profile=memory-safe \
    -c "$FIXTURES/covered_value.cpp" -o "$run/unrecorded.o" 2> "$run/unrecorded.err"; then
    fail "a compile whose record could not be written was accepted"
fi
grep -q 'could not be recorded for the reference checker' "$run/unrecorded.err" ||
    fail "the unwritten record was not named: $(cat "$run/unrecorded.err")"

echo "resource reference: $negatives negative records refused"
