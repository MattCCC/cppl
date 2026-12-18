#!/usr/bin/env bash
# SPEC: TU-004, LAW-002, LAW-003, LAW-007, TRUSTED-002
# Capture both sides of Law exchange. A recorded proof must be checked
# against the receiving unit's obligation and all its local premises.
set -euo pipefail
root=$1 compiler=$2 checker=$3 work=$4
mkdir -p "$work"

exchange() {
    local producer=$1 consumer=$2 expected=$3 result
    local interface="$work/$producer.cppli"
    "$compiler" -std=c++23 -c "$root/tests/fixtures/law_exchange/$producer.cpp" \
        -o "$work/$producer.o" "--cppl-emit-interface=$interface"
    CPPL_CAPTURE_REFINEMENT=1 "$compiler" -std=c++23 -c "$root/tests/fixtures/law_exchange/$consumer.cpp" \
        -o "$work/$consumer.o" "--cppl-import-interface=$interface" "--cppl-emit-evidence=$work/$consumer"
    result=$("$root/tools/formal/validate-refinement.sh" "$checker" --observe "$work/$consumer.refinement.wire")
    [[ $result == "OBSERVATION-MATCH $expected" ]] || {
        echo "unexpected observation of $consumer: $result" >&2; exit 1; }
}

refuse_change() {
    local original="$work/$1.refinement.wire" status=0
    sed "$3" "$original" > "$work/changed.wire"
    if cmp -s "$original" "$work/changed.wire"; then
        echo "missing record for $2" >&2; exit 1
    fi
    "$checker" --observe "$work/changed.wire" > "$work/changed.out" 2> "$work/changed.err" || status=$?
    [[ $status == 1 && ! -s "$work/changed.out" && -s "$work/changed.err" ]] || {
        echo "expected refusal of $2 (exit $status)" >&2; exit 1; }
}

exchange prover user 'claims=2 proven=2 relative=0 trusted=0'
exchange relative relative_trusting 'claims=6 proven=0 relative=3 trusted=3'
grep -q '(R VLawRef ' "$work/relative_trusting.refinement.wire"
grep -q '(R OLawUse ' "$work/relative_trusting.refinement.wire"

refuse_change user 'unbound Law' 's/(R ORecordedLaw (N [0-9]*) /(R ORecordedLaw (N 4000000000) /'
refuse_change user 'mismatched source' 's/\((R ORecordedLaw (N [0-9]*) \)(B x[0-9a-f]*)/\1(B x61)/'
refuse_change user 'altered proof' \
    's/\((R ORecordedLaw (N [0-9]*) (B x[0-9a-f]*) (L) (R KProof (R KAllI (R KType (R KIntType \)(N 32)/\1(N 16)/'
refuse_change relative_trusting 'different trusted premise' \
    's/\((R ORecordedLaw (N [0-9]*) (B x[0-9a-f]*) (L (R OPremise \)(N [0-9]*)/\1(N 4000000000)/'
refuse_change relative_trusting 'missing reference identity' 's/(R VLawRef (N [0-9]*))/(R VLawRef)/'
refuse_change relative_trusting 'invalid Law use' 's/(R OLawUse (B x[0-9a-f]*) /(R OLawUse (N 0) /'
