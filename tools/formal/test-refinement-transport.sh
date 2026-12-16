#!/bin/sh
# Negative smoke tests of the real extracted adapter. A refusal must be
# explicit (exit 1), with no stdout result. A crash is not a passing test.
# WIRE is the compiler's observation of the identity unit in tests/formal/refinement.sh:
# it is accepted as captured, and refused after each change listed below.
# CERTIFIED receives the certification input made of it.
set -eu
case "$#" in 1) ;; 3) [ -f "$2" ] || exit 2 ;; *) set -- /nonexistent ;; esac
[ -x "$1" ] || { echo 'usage: test-refinement-transport.sh CHECKER [WIRE CERTIFIED]' >&2; exit 2; }
checker=$1
wire=${2:-}
certified=${3:-}
case "$checker" in /*) ;; *) checker="$PWD/$checker" ;; esac
work=$(mktemp -d "${TMPDIR:-/tmp}/cppl-refinement-transport.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 130' INT
trap 'exit 143' HUP TERM
refuses() {
    status=0
    "$checker" "$1" "$work/input" > "$work/stdout" 2> "$work/stderr" || status=$?
    if [ "$status" -ne 1 ] || [ -s "$work/stdout" ] || [ ! -s "$work/stderr" ]; then
        echo "unexpected transport result for $1: $2 (exit $status)" >&2
        cat "$work/stderr" >&2
        exit 1
    fi
}
reject() {
    printf '%s\n' "$2" > "$work/input"
    refuses "$1" "$2"
}
for mode in --observe --goals --certify-scalar --rocq-scalar; do
    reject "$mode" '(R Compilation)'
    reject "$mode" '(R CertificationInput (R Compilation) none)'
    reject "$mode" '(R Compilation (N 1))'
    reject "$mode" '(R Unknown)'
done
for mode in --observe --goals --certify-scalar --emit-rocq --rocq-scalar; do
    reject "$mode" '(R Compilation) trailing'
    reject "$mode" '(R Compilation (B x0))'
    reject "$mode" '(R Compilation (B xGG))'
    reject "$mode" '(R Compilation (N -1))'
    reject "$mode" '(R Compilation (N 18446744073709551616))'
    reject "$mode" '(R Compilation (I 170141183460469231731687303715884105728))'
    reject "$mode" '(R Compilation (N 01))'
    reject "$mode" '(R Compilation (I -0))'
    reject "$mode" '(R bad-tag)'
    reject "$mode" '(R Compilation (S none none))'
    reject "$mode" '(R Compilation'
done
# A data-only export is allowed even without a proof, but never includes an
# acceptance theorem. Source bytes are represented as numeric data.
printf '%s\n' '(R Unknown (B x225c0a))' > "$work/input"
"$checker" --emit-rocq "$work/input" > "$work/Observed.v"
grep -F '(DBytes [34%N;92%N;10%N])' "$work/Observed.v" >/dev/null
if grep -F 'Example observed_scalar_certificate' "$work/Observed.v" >/dev/null; then
    echo 'data-only exporter emitted a certificate' >&2; exit 1
fi
printf '%s\n' 'refinement transport smoke tests passed'
[ -n "$wire" ] || exit 0

accepts() {
    "$checker" "$1" "$work/input" > "$work/stdout" 2> "$work/stderr" &&
        grep -Fx "$2" "$work/stdout" > /dev/null || {
        echo "expected from $1: $2" >&2
        cat "$work/stdout" "$work/stderr" >&2
        exit 1
    }
}
# change MODE WHAT EDIT: the edit must apply, and must not survive MODE.
changes=0
change() {
    sed "$3" "$work/accepted" > "$work/input"
    if cmp -s "$work/accepted" "$work/input"; then
        echo "the observation no longer has the text this change edits: $2" >&2
        exit 1
    fi
    refuses "$1" "$2"
    changes=$((changes + 1))
}
certification() { printf '(R CertificationInput %s (L %s))\n' "$(cat "$wire")" "$1" > "$work/input"; }

# Kernel evidence for the two goals the model reconstructs from the unit:
#   definedness  forall x : i32, 1 = 1
#   result       forall x r : i32, r = x -> (r == x) = 1
i32='(R KType (R KIntType (N 32) (N 0)))'
returned="(R KProp (R KEq $i32 (R KTerm (R KVar (N 1))) (R KTerm (R KVar (N 0)))))"
refl='(R KProof (R KRefl))'
# The last step: r <> x contradicts r = x on either side, once the wrap of
# r - x is split around zero. Rows 4 and 5 are r = x, 6 and 7 the range.
sum() { printf '(R KCertificate (R KFarkas (L (R Coefficient (N %s) (I 1)) (R Coefficient (N %s) (I 1)) (R Coefficient (N 9) (I %s)))))' "$@"; }
split() { printf '(R KCertificate (R KSplit (L (R Coefficient (N 2) (I 1))) (I %s) %s %s))' "$@"; }
below=$(split 0 "$(sum 4 8 4294967296)" "$(sum 5 6 4294967296)")
above=$(split 1 "$(sum 4 7 4294967296)" "$(sum 5 8 4294967296)")
equal="(R KProof (R KLinear (L (R KArithmeticFact $returned (R KProof (R KHyp (N 0))))) (R KCertificate (R KDisjunctionCases (N 0) $below $above))))"
definedness="(S (R KProof (R KAllI $i32 $refl)))"
result="(R KProof (R KImpI $returned $equal))"
result="(S (R KProof (R KAllI $i32 (R KProof (R KAllI $i32 $result)))))"

cp "$wire" "$work/accepted"
cp "$wire" "$work/input"
accepts --observe 'OBSERVATION-MATCH claims=1 proven=1 relative=0 trusted=0'
refuses --certify-scalar 'an observation without proofs of the reconstructed goals'
certification "$definedness $result"
cp "$work/input" "$work/certified"
accepts --certify-scalar 'SCALAR-FRAGMENT-CERTIFIED claims=2 functions=1'
refuses --observe 'a certification input in place of an observation'

# Drift: a wire of another version, or a record of another shape.
hex='[0-9a-f]*'
for mode in --observe --goals --certify-scalar --rocq-scalar; do
    case "$mode" in --certify-scalar|--rocq-scalar) cp "$work/certified" "$work/accepted" ;; esac
    change "$mode" 'another wire version' 's/(R Compilation (N [0-9]*)/(R Compilation (N 1)/'
    change "$mode" 'a renamed record' 's/(R VFunction /(R VMethod /'
    change "$mode" 'a missing field' 's/(R VInt (N 32) true)/(R VInt (N 32))/'
    change "$mode" 'an additional field' 's/(R VInt (N 32) true)/(R VInt (N 32) true none)/'
    change "$mode" 'exchanged fields' 's/(R VInt (N 32) true)/(R VInt true (N 32))/'
    change "$mode" 'a field of another sort' 's/(R VInt (N 32) true)/(R VInt (I 32) true)/'
done
# Tampering with the recorded judgments, whatever the mode.
for mode in --observe --certify-scalar; do
    case "$mode" in --observe) cp "$wire" "$work/accepted" ;; *) cp "$work/certified" "$work/accepted" ;; esac
    change "$mode" 'another kernel' "s/(B x6370706c2d6b65726e656c2d$hex)/(B x6370706c2d6b65726e656c2d30)/"
    change "$mode" 'another formal core' "s/(B x6370706c2d636f72652d$hex)/(B x6370706c2d636f72652d30)/"
    change "$mode" 'another target' "s/\\((R Compilation (N [0-9]*) (B x$hex) \\)(B x$hex)/\\1(B x00)/"
    change "$mode" 'changed runtime source' "s/(B x$hex) (R VModule /(B x00) (R VModule /"
    change "$mode" 'a changed goal' 's/\((R OObligation [^K]*(R KProp (R KForall (R KType (R KIntType (N \)32/\116/'
    change "$mode" 'a replaced proof' 's/(R KProof (R KRefl))/(R KProof (R KHyp (N 0)))/'
    change "$mode" 'a withheld proof' 's/ (L (S (R KProof .* (R OTrustClosure / (L none) (R OTrustClosure /'
    change "$mode" 'a dropped result' 's/ (L (R OResult .* (L (S (R KProof (R KAllI .* (R OTrustClosure / (L) (L) (R OTrustClosure /'
    change "$mode" 'a dropped export' 's/ (L (R AEntry .* (L (R AbiPair / (L) (L (R AbiPair /'
    change "$mode" 'another runtime symbol' "s/\\((R AbiPair (B x$hex) (B x$hex)\\) (B x$hex)/\\1 (B x00)/"
    change "$mode" 'an analysis with errors' "s/ (L) (L) false (B x$hex) (B x)) (L/ (L) (L) true (B x) (B x)) (L/"
done
# Tampering only a certification can notice: the observation claims no
# agreement between the resolved body, the verification IR and the contract.
change --certify-scalar 'a resolved body that is not the verified one' \
    's/\((R CExpr [^P]*\)(R CParameterRef (N 0) (B x78))/\1(R CIntLiteral (I 0))/'
# The fixture has one function, identity. Change only one side of the
# recorded descriptor; keep the USR, types, body and proof evidence intact.
change --certify-scalar 'another AST qualified name' \
    's/\((R CFunction (B x[0-9a-f]*) (B x6964656e74697479) \)(B x6964656e74697479)/\1(B x00)/'
change --certify-scalar 'another VIR qualified name' \
    's/\((R VFunction (N [0-9]*) (B x[0-9a-f]*) \)(B x6964656e74697479)/\1(B x00)/'
# CFunction.location is immediately followed by has_body, unlike expression
# locations. Change its line only, retaining the file, column and shape.
change --certify-scalar 'another AST declaration location' \
    's/\((R Location (B x[0-9a-f]*) \)(N [0-9]*)\( (N [0-9]*)) true \)/\1(N 999999)\2/'
# Change only the independently recorded Clang clause, leaving the VIR
# contract and the original kernel proofs intact.
change --certify-scalar 'a changed resolved contract predicate' 's/(R CBinary (N 5) /(R CBinary (N 6) /'
# This fixture has exactly one source/probe association and no precondition.
change --certify-scalar 'a missing source clause association' \
    "s/ (L (L (B x$hex) (B x$hex))) (L) (L)) (L (S (R KProof / (L) (L) (L)) (L (S (R KProof /"
# Descriptive fields: the recorded report, names and correctness label.
change --certify-scalar 'another count of erased spans' 's/(R ErasureReport (N [0-9]*)/(R ErasureReport (N 9)/'
change --certify-scalar 'another count of erased bytes' 's/\((R ErasureReport (N [0-9]*) \)(N [0-9]*)/\1(N 1)/'
change --certify-scalar 'a report of a program erasure did not keep' 's/\((R ErasureReport .* true true true true true \)true/\1false/'
change --certify-scalar 'another contract name' 's/(R OContract (B x6964656e74697479)/(R OContract (B x00)/'
change --certify-scalar 'another obligation subject' 's/\((R OObligation (B x[0-9a-f]*) (N [0-9]*) \)(B x6964656e74697479)/\1(B x00)/'
change --certify-scalar 'another exported name' 's/\((R AEntry (B x[0-9a-f]*) \)(B x6964656e74697479)/\1(B x00)/'
change --certify-scalar 'another exported statement' 's/\((R AEntry (B x[0-9a-f]*) (B x[0-9a-f]*) \)(B x[0-9a-f]*)/\1(B x00)/'
change --certify-scalar 'another exported contract text' 's/\((R AEntry (B x[0-9a-f]*) (B x[0-9a-f]*) (B x[0-9a-f]*) \)(B x[0-9a-f]*)/\1(B x00)/'
change --certify-scalar 'an exported contract of partial correctness' \
    's/\((R AEntry (B x[0-9a-f]*) (B x[0-9a-f]*) (B x[0-9a-f]*) (B x[0-9a-f]*) \)(N 0)/\1(N 1)/'
change --certify-scalar 'another contract' 's/(R VBinary (N 3) /(R VBinary (N 4) /'
change --certify-scalar 'a vacuous claim' 's/ false none)) \(.* (L (R AEntry \)/ true none)) \1/'
change --certify-scalar 'a wrong multiplier' 's/(I 4294967296)/(I 1)/'
for proofs in '' "$definedness" "none $result" "$definedness none" "$result $definedness" "$definedness $result none"; do
    certification "$proofs"
    refuses --certify-scalar "proofs other than the ones owed: $proofs"
done
cp "$work/certified" "$certified"
printf '%s\n' "refinement snapshot tests passed: $changes changed observations refused"
