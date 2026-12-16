#!/usr/bin/env bash
# What `cppl explain` shows of a written proof: the goal each statement was
# given and what it left, with the names the source uses. It is a description
# of the evidence offered, never a verdict: a statement closes a goal only in a
# proof the kernel accepted (TRUST.md 5.1).
set -euo pipefail

CPPL="$1"
FIXTURES="$2"
WORK="$3"

mkdir -p "$WORK"
run=$(mktemp -d "$WORK/explain-proofs.XXXXXX")

fail() {
    echo "$1" >&2
    exit 1
}

# obligation_of <fixture> <law>: the identity of the law's obligation.
obligation_of() {
    { "$CPPL" prove -std=c++20 "$1" 2> /dev/null || true; } |
        sed -n "s/.* law proposition '$2' \[obligation \([0-9a-f]\{16\}\)\].*/\1/p"
}

# explained <fixture> <law>: what `cppl explain` says of the law's proofs, each
# position without its column, into $run/states.
explained() {
    local id
    id=$(obligation_of "$1" "$2")
    [ -n "$id" ] || fail "'cppl prove' does not report law '$2'"
    "$CPPL" explain -std=c++20 "--cppl-obligation=$id" "$1" > "$run/explained" 2> "$run/errors" || true
    sed -n '/^  proof: /,$p' "$run/explained" |
        sed -e 's/ at [^ ]*:\([0-9]*\):[0-9]*, / at \1, /' -e 's/^\( *\)\([0-9]*\):[0-9]*: /\1\2: /' > "$run/states"
}

same() {
    if ! diff -u - "$run/states" > "$run/difference"; then
        cat "$run/difference" "$run/errors" >&2
        fail "the proof states of '$1' are not the ones expected"
    fi
}

# An accepted proof: the premise the goal supposes, then the name it is given.
explained "$FIXTURES/conditional_proof.cpp" increment_is_stable
same increment_is_stable << 'EOF'
  proof:          'increment_is_stable_holds' at 23, accepted by the kernel
    assuming add_one(x) == x
    to prove add_one(x) == x
    26: assume premise
      given premise : add_one(x) == x
      to prove add_one(x) == x
    27: exact premise
      closes the goal
EOF

# Each arm of an induction is a goal of its own. The subject is gone in the zero
# arm and is the predecessor in the other, never a number.
explained "$FIXTURES/induction.cpp" zero_add
for line in "      case 'zero':" "        to prove add(0, 0) == 0" "      case 'successor(pred)':" \
    "          given below : pred < 4294967295" "          given hypothesis : add(0, pred) == pred" \
    "        50: refl" "          closes the goal"; do
    grep -qxF "$line" "$run/states" || {
        cat "$run/states" >&2
        fail "an induction's states do not say: $line"
    }
done
if grep -q "#[0-9]\|binder [0-9]" "$run/states"; then
    fail "a proof state names a variable by its position"
fi

# A false law: the statement offers evidence, and nothing is closed.
explained "$FIXTURES/negative/false_proof.cpp" add_one_changes_nothing
same add_one_changes_nothing << 'EOF'
  proof:          'add_one_changes_nothing_holds' at 13, not accepted
    to prove add_one(x) == x
    16: refl
      offers evidence for the goal, in a proof the kernel did not accept
EOF

# The statement that is refused is named as the one that is.
short="$FIXTURES/negative/proof_states.cpp"
explained "$short" stable_means_three
same stable_means_three << 'EOF'
  proof:          'stable_means_three_holds' at 14, not accepted
    assuming add_one(x) == x
    to prove x == 3
    17: assume premise
      given premise : add_one(x) == x
      to prove x == 3
    18: exact premise
      refused: the error reported here says why
EOF

# So is a goal no statement is written for.
explained "$short" stable_means_four
grep -q "^    [0-9]*: no statement is written for this goal$" "$run/states" || {
    cat "$run/states" >&2
    fail "'cppl explain' does not show the goal left open"
}
if grep -q "closes the goal\|accepted by the kernel" "$run/states"; then
    fail "a proof that was refused is described as accepted"
fi

# The same as JSON, where no refused proof is accepted either.
"$CPPL" explain --cppl-json -std=c++20 "$short" > "$run/short.json" 2> /dev/null &&
    fail "'cppl explain' succeeded for refused proofs"
for field in '"statement": "assume premise"' '"evidence": "refused"' '"evidence": "open"' '"accepted": false' \
    '"parent": 0' '"to_prove": "x == 3"' '"name": "premise"'; do
    grep -qF "$field" "$run/short.json" || fail "a proof's states as JSON do not include $field"
done
if grep -qF '"accepted": true' "$run/short.json"; then
    fail "a refused proof is accepted as JSON"
fi

echo "cppl explain shows what each statement of a proof was given and what it left"
