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

refuse_wire() {
    local original="$work/$1.refinement.wire" status=0
    if cmp -s "$original" "$work/changed.wire"; then
        echo "missing record for $2" >&2; exit 1
    fi
    "$checker" --observe "$work/changed.wire" > "$work/changed.out" 2> "$work/changed.err" || status=$?
    [[ $status == 1 && ! -s "$work/changed.out" && -s "$work/changed.err" ]] || {
        echo "expected refusal of $2 (exit $status)" >&2; exit 1; }
}

refuse_change() {
    sed "$3" "$work/$1.refinement.wire" > "$work/changed.wire"
    refuse_wire "$1" "$2"
}

exchange prover user 'claims=2 proven=2 relative=0 trusted=0'
exchange relative relative_trusting 'claims=6 proven=0 relative=3 trusted=3'
grep -q '(R VLawRef ' "$work/relative_trusting.refinement.wire"
grep -q '(R OLawUse ' "$work/relative_trusting.refinement.wire"

# Exchange the two complete premise records of a successful verdict only.
# This preserves both identities, their declarations and the recorded proof.
# Wire strings are hex tokens, so parentheses delimit records unambiguously.
LC_ALL=C awk '
    function finish(s, start,    depth, i, c) {
        for (i=start; i<=length(s); i++) {
            c=substr(s,i,1)
            if (c=="(") depth++
            if (c==")" && --depth==0) return i
        }
        exit 2
    }
    BEGIN { verdict="(R OVerdict (N 0) (B x) (L "; premise="(R OPremise " }
    {
        offset=0
        while (!swapped && (pos=index(substr($0,offset+1),verdict premise))) {
            first=offset+pos+length(verdict)
            offset=finish($0,first)
            second=offset+2
            if (substr($0,second,length(premise))!=premise) continue
            last=finish($0,second)
            print substr($0,1,first-1) substr($0,second,last-second+1) " " substr($0,first,offset-first+1) substr($0,last+1)
            swapped=1
            next
        }
        print
    }
    END { if (!swapped) exit 2 }
' "$work/relative_trusting.refinement.wire" > "$work/changed.wire"
refuse_wire relative_trusting 'reordered verdict premises'

refuse_change user 'unbound Law' 's/(R ORecordedLaw (N [0-9]*) /(R ORecordedLaw (N 4000000000) /'
refuse_change user 'mismatched source' 's/\((R ORecordedLaw (N [0-9]*) \)(B x[0-9a-f]*)/\1(B x61)/'
refuse_change user 'altered proof' \
    's/\((R ORecordedLaw (N [0-9]*) (B x[0-9a-f]*) (L) (R KProof (R KAllI (R KType (R KIntType \)(N 32)/\1(N 16)/'
refuse_change relative_trusting 'different trusted premise' \
    's/\((R ORecordedLaw (N [0-9]*) (B x[0-9a-f]*) (L (R OPremise \)(N [0-9]*)/\1(N 4000000000)/'
refuse_change relative_trusting 'missing reference identity' 's/(R VLawRef (N [0-9]*))/(R VLawRef)/'
refuse_change relative_trusting 'invalid Law use' 's/(R OLawUse (B x[0-9a-f]*) /(R OLawUse (N 0) /'
