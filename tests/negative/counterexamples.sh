#!/usr/bin/env bash
# A refused claim whose goal is false at some value is reported with that value:
# a counterexample, a diagnostic only (SPEC.md CEX-001). It never changes the
# verdict: the claim is refused, UNRESOLVED, and no program is produced, exactly
# as it would be without one. A refused claim that holds at every value gets no
# counterexample, and is refused all the same: finding none proves nothing
# (SPEC.md CEX-002). The accepted halves, one step inside each edge, are in
# fixtures/counterexamples.cpp (e2e/counterexamples.sh).
set -euo pipefail

CPPL="$1"
FIXTURES="$2"
WORK="$3"

mkdir -p "$WORK"
run=$(mktemp -d "$WORK/counterexamples.XXXXXX")
cd "$FIXTURES"

fail() {
    echo "$1" >&2
    exit 1
}

# refuse <fixture> <counterexample or "none">: the fixture is refused, writes no
# program, is never called proven, and its diagnostic names the counterexample,
# or names none.
refuse() {
    local fixture="$1" values="$2" name
    name=$(basename "$fixture" .cpp)
    local status=0
    "$CPPL" -std=c++20 "$fixture" -o "$run/$name" > "$run/$name.out" 2> "$run/$name.err" || status=$?
    [ "$status" -ne 0 ] || fail "$fixture was accepted"
    [ ! -e "$run/$name" ] || fail "a program was produced for $fixture"
    grep -q "PROVEN" "$run/$name.err" "$run/$name.out" && fail "$fixture was described as proven"
    grep -Eq "note: obligation [0-9a-f]{16}, status UNRESOLVED$" "$run/$name.err" ||
        fail "$fixture: the refused obligation is not UNRESOLVED"
    if [ "$values" = none ]; then
        if grep -q "note: counterexample:" "$run/$name.err"; then
            cat "$run/$name.err" >&2
            fail "$fixture holds at every value, and a counterexample was reported"
        fi
    else
        grep -qx "  $fixture:[0-9]*:[0-9]*: note: counterexample: the goal is false when $values" "$run/$name.err" || {
            cat "$run/$name.err" >&2
            fail "$fixture: no counterexample '$values'"
        }
        [ "$(grep -c "note: counterexample:" "$run/$name.err")" = 1 ] ||
            fail "$fixture: more than one counterexample for one refused obligation"
    fi
}

# The values at which each claim is false, outermost first, named as written.
refuse negative/counterexample_sum_past_bound.cpp "x = 1, y = 2147483647"
refuse negative/counterexample_ratio_by_zero.cpp "x = 0, y = 0"
refuse negative/counterexample_law_at_max.cpp "x = 4294967295"
refuse negative/arith_int32_max_plus_one.cpp "x = 2147483647"
# Found at a literal of the goal plus one, past the bound it states.
refuse negative/arith_int32_large_product.cpp "x = 2147484"
refuse negative/arith_division_by_zero.cpp "x = 0, y = 0"
refuse false_law.cpp "x = 0"
refuse negative/counterexample_none_for_a_true_law.cpp none

# states <fixture> <pattern>...: the fixture is refused, and its diagnostic has
# a note matching each pattern whole. Values the path binds are named by what
# they are: a member, a loop's state at its head, a call's result.
states() {
    local fixture="$1" name pattern
    name=$(basename "$fixture" .cpp)
    shift
    if "$CPPL" -std=c++20 "$fixture" -o "$run/$name" > "$run/$name.out" 2> "$run/$name.err"; then
        fail "$fixture was accepted"
    fi
    [ ! -e "$run/$name" ] || fail "a program was produced for $fixture"
    for pattern in "$@"; do
        grep -Eqx "  $fixture:[0-9]+:[0-9]+: note: $pattern" "$run/$name.err" || {
            cat "$run/$name.err" >&2
            fail "$fixture: no note '$pattern'"
        }
    done
}
false_when="counterexample: the goal is false when"
states negative/counterexample_member.cpp "$false_when l\.low = 3, l\.high = 4" \
    "assuming: l\.low == 3" "assuming: l\.high <= 4" "to prove: l\.high <= l\.low"
states negative/counterexample_loop_state.cpp "$false_when limit = ([0-9]+), i at line 9 = \1" \
    "assuming: i at line 9 <= limit" "assuming: i at line 9 >= limit" "to prove: i at line 9 < limit"
states negative/counterexample_call_result.cpp "$false_when limit = ([0-9]+), counted\(limit\) = \1" \
    "assuming: counted\(limit\) <= limit" "to prove: counted\(limit\) < limit"
states negative/counterexample_sequence.cpp "$false_when size\(s\) = [1-9][0-9]*, at\(s, 0\) = (0|-[0-9]+)"
states negative/counterexample_set.cpp \
    "$false_when .*contains\(b, (-?[0-9]+)\) = 1, binder 3 = \1, where no set or map holds another key"
# A premise about every object, and a set whose keys are objects.
states negative/counterexample_object_premise.cpp "$false_when bound = (1[0-9]|20)"
states negative/counterexample_object_key.cpp \
    "$false_when contains\(cells, \{1, (-?[0-9]+)\}\) = 1, cell\.row = 1, cell\.column = \1, where no set or map holds another key"

# SPEC: CEX-001, CEX-002, ARITH-006, ARITH-007. The three
# scalar witnesses and the single pair are away from all literals.
# Both the square Law and the signed multiplication fail at 1234.
nonlinear=negative/counterexample_nonlinear.cpp
states "$nonlinear" "$false_when x = 1234" "$false_when x = 1234567, y = 997" \
    "$false_when d = 123456" "$false_when n = -123641" "to prove: x \\* 2000000 fits i32"
[ "$(grep -c 'note: counterexample: .* x = 1234$' "$run/counterexample_nonlinear.err")" = 2 ] ||
    fail "missing the overflow witness or the separate Law"
"$CPPL" explain --cppl-json -std=c++20 "$nonlinear" > "$run/nonlinear.json" 2> "$run/nonlinear.err" &&
    fail "witness changed a verdict"
sed -n '/^  "diagnostics": \[$/,/^  \],$/p' "$run/nonlinear.json" > "$run/witnesses.json"
for field in '"status": "UNRESOLVED"' '"counterexample_search": "found"' '"evaluation": "kernel_normalization"'; do
    [ "$(grep -Fc "$field" "$run/witnesses.json")" = 5 ] || fail "lost a failure or its witness in JSON"
done
for value in -123641 1234 1234567 997 123456; do
    grep -Fq "\"value\": \"$value\"" "$run/witnesses.json" || fail "missing value $value"
done

for command in check prove explain; do
    "$CPPL" "$command" --cppl-json -std=c++20 negative/counterexample_law_at_max.cpp \
        > "$run/rejected.json" 2> "$run/rejected.err" && fail "JSON changed the verdict"
    grep -Fq '"schema": "cppl-diagnostics-1"' "$run/rejected.json"
    grep -Fq '"status": "UNRESOLVED"' "$run/rejected.json"
    grep -Fq '"value": "4294967295"' "$run/rejected.json"
    grep -Fq '"name": "x"' "$run/rejected.json"
    grep -Fq '"hypotheses":' "$run/rejected.json"
    grep -Fq '"conclusion":' "$run/rejected.json"
    sed -n '/^  "diagnostics": \[$/,/^  \],$/p' "$run/rejected.json" > "$run/proof.json"
    grep -Eq '"obligation_digest": "[0-9a-f]{64}"' "$run/proof.json"
    grep -Fq '"origin": "law proposition"' "$run/proof.json"
    grep -Fq '"subject": "successor_is_larger"' "$run/proof.json"
    grep -Fq '"to_prove": "successor(x) > x"' "$run/proof.json"
    grep -Fq '"x <= 4294967295"' "$run/proof.json"
    grep -Fq '"counterexample_search": "found"' "$run/proof.json"
    grep -Fq '"closed_collections": false' "$run/proof.json"
    grep -Fq '"evaluation": "kernel_normalization"' "$run/proof.json"
done
"$CPPL" explain --cppl-json -std=c++20 negative/counterexample_set.cpp \
    > "$run/closed.json" 2> "$run/closed.err" && fail "closed model changed the verdict"
[ "$(grep -c '"closed_collections": true' "$run/closed.json")" = 2 ] || fail "lost closed collection restriction"
"$CPPL" prove --cppl-json -std=c++20 negative/trusted_premise_still_owed.cpp \
    > "$run/relative.json" 2> "$run/relative.err" && fail "trusted premise bypassed"
grep -A1 '"offered_trusted_laws": \[' "$run/relative.json" | { grep -Fq '"device_bound"' && cat > /dev/null; }
"$CPPL" explain --cppl-json -std=c++20 negative/counterexample_none_for_a_true_law.cpp \
    > "$run/unknown.json" 2> "$run/unknown.err" && fail "missing witness changed the verdict"
grep -Fq '"counterexample": null' "$run/unknown.json"
grep -Fq '"counterexample_search": "none_found"' "$run/unknown.json"
grep -Fq '"counterexample_model": null' "$run/unknown.json"
"$CPPL" prove --cppl-json -std=c++20 counterexamples.cpp > "$run/accepted.json"
grep -Fq '"status": "PROVEN"' "$run/accepted.json"
grep -Fq '"selection_found": true' "$run/accepted.json"
grep -Fq '"counterexample_search": "not_run"' "$run/accepted.json"

# unresolved_id <file>: the identity the diagnostic in <file> gives its one
# unresolved obligation.
unresolved_id() {
    local id
    id=$(sed -n 's/.*note: obligation \([0-9a-f]\{16\}\), status UNRESOLVED$/\1/p' "$1")
    [ "$(printf '%s\n' "$id" | grep -c .)" = 1 ] || fail "$1: not exactly one unresolved obligation"
    printf '%s' "$id"
}

# The whole diagnostic, exactly: the counterexample stands beside the goal it
# refutes, and the verdict after it is unchanged.
law_at_max_id=$(unresolved_id "$run/counterexample_law_at_max.err")
cat > "$run/law_at_max.expected" <<EOF
negative/counterexample_law_at_max.cpp:10:5: error [kernel-rejection]: law 'successor_is_larger' is not proven
  negative/counterexample_law_at_max.cpp:10:5: note: goal: forall u32. (Eq<u1>(le:u32(#0, 4294967295:u32), 1:u1) -> Eq<u1>(gt:u32(def#0(#0), #0), 1:u1))
  negative/counterexample_law_at_max.cpp:10:5: note: assuming: x <= 4294967295
  negative/counterexample_law_at_max.cpp:10:5: note: to prove: successor(x) > x
  negative/counterexample_law_at_max.cpp:10:5: note: counterexample: the goal is false when x = 4294967295
  negative/counterexample_law_at_max.cpp:10:5: note: the kernel did not accept the evidence: reflexivity requires definitionally equal terms, but gt(successor(#0), #0) reduces to lt(#0, add_wrap(#0, 1)) while 1 reduces to 1
  negative/counterexample_law_at_max.cpp:10:5: note: obligation $law_at_max_id, status UNRESOLVED
EOF
if ! diff -u "$run/law_at_max.expected" "$run/counterexample_law_at_max.err"; then
    fail "the refusal of counterexample_law_at_max.cpp is not the one expected"
fi

# `cppl prove` and `cppl explain` report the same verdict and the same values.
status=0
"$CPPL" prove -std=c++20 negative/counterexample_sum_past_bound.cpp > "$run/prove.out" 2> "$run/prove.err" ||
    status=$?
[ "$status" -ne 0 ] || fail "'cppl prove' succeeded for a refused claim"
grep -q ": UNRESOLVED operation has defined behavior 'sum_past_bound' \[obligation [0-9a-f]\{16\}\]: " \
    "$run/prove.out" || fail "'cppl prove' did not report the refused obligation UNRESOLVED"
grep -Eqx "[0-9]+ obligations: [0-9]+ PROVEN, 0 TRUSTED, 1 UNRESOLVED" "$run/prove.out" ||
    fail "'cppl prove' did not count one unresolved obligation"

"$CPPL" explain -std=c++20 negative/counterexample_none_for_a_true_law.cpp > "$run/none.out" 2> "$run/none.err" &&
    fail "'cppl explain' succeeded for a refused claim"
none_id=$(unresolved_id "$run/counterexample_none_for_a_true_law.err")
grep -qx "obligation $none_id: UNRESOLVED" "$run/none.out" ||
    fail "'cppl explain' did not explain the refusal by the identity its diagnostic gives"
grep -qx "  counterexample: none found" "$run/none.out" ||
    fail "'cppl explain' did not say that no counterexample was found"
"$CPPL" explain -std=c++20 negative/counterexample_law_at_max.cpp > "$run/max.out" 2> "$run/max.err" &&
    fail "'cppl explain' succeeded for a refused claim"
grep -qx "  counterexample: the goal is false when x = 4294967295" "$run/max.out" ||
    fail "'cppl explain' did not name the counterexample"
grep -qx "  assuming:       x <= 4294967295" "$run/max.out" ||
    fail "'cppl explain' did not state the precondition as an assumption"
# The values stand with the obligation they refute, not only in its diagnostic.
"$CPPL" prove --cppl-json -std=c++20 negative/counterexample_law_at_max.cpp 2> /dev/null |
    sed -n '/"obligations": \[$/,$p' > "$run/witness.json" || true
grep -Fq '"value": "4294967295"' "$run/witness.json" ||
    fail "an obligation's JSON does not carry its counterexample"

echo "refused claims name the values that falsify them, and a counterexample never changes a verdict"
