#!/usr/bin/env bash
# SPEC: EXISTS-001, EXISTS-003, EXISTS-005, DEFINEDBEHAVIOR-004, DEFINEDBEHAVIOR-005, ARITH-008, ARITH-010, ARITH-014, PROOF-012, SPECEXPR-002
#
# The features of 1.1.0 used together, refused. Each program is
# `fixtures/feature_interactions.cpp` with one change that makes a claim false
# or unprovable, refused in every language mode with its diagnostic, writing no
# program and never described as proven. Then one existential whose witness
# exists only where C++20 defines a signed shift: refused before C++20, where
# shifting a negative value is undefined and no witness makes it defined, and
# proven from C++20.
set -euo pipefail
CPPL="$1"
FIXTURES="$2"
WORK="$3"
mkdir -p "$WORK"
run=$(mktemp -d "$WORK/feature-interactions.XXXXXX")
fixture="$FIXTURES/feature_interactions.cpp"

fail() {
    echo "$1" >&2
    if [ -n "${2:-}" ]; then
        cat "$2" >&2
    fi
    exit 1
}

# variant <name> <sed script>: the fixture with one change, which must apply.
variant() {
    sed "$2" "$fixture" > "$run/$1.cpp"
    ! cmp -s "$fixture" "$run/$1.cpp" || fail "the change for $1 did not apply"
}

# refuse <name> <diagnostic>...: the variant is refused in every mode with each
# diagnostic, writes no program and is not described as proven.
refuse() {
    local name="$1" standard diagnostic status
    shift
    for standard in c++17 c++20 c++23 c++26; do
        status=0
        "$CPPL" "-std=$standard" "$run/$name.cpp" -o "$run/$name-$standard" > "$run/$name-$standard.log" 2>&1 ||
            status=$?
        [ "$status" -eq 1 ] || fail "$name ($standard) ended with status $status, not a refusal" "$run/$name-$standard.log"
        [ ! -e "$run/$name-$standard" ] || fail "a program was produced for $name ($standard)"
        if grep -q 'PROVEN' "$run/$name-$standard.log"; then
            fail "$name ($standard) was described as proven" "$run/$name-$standard.log"
        fi
        for diagnostic in "$@"; do
            grep -qF -- "$diagnostic" "$run/$name-$standard.log" ||
                fail "$name ($standard) was not refused with: $diagnostic" "$run/$name-$standard.log"
        done
    done
}

# SPEC: EXISTS-003
# The caller's bound no longer gives the callee's existential a witness below
# 1000: the call's precondition stays open, decided neither way.
variant call_precondition 's/^    expects (n < 1000u)$/    expects (n < 2000u)/'
refuse call_precondition \
    "call_precondition.cpp:34:12: error [kernel-rejection]: call-site precondition for 'halve_twice -> halve_even' is not proven" \
    "status UNRESOLVED"

# SPEC: DEFINEDBEHAVIOR-004, EXISTS-005
# The witness may reach 32, so the count is not shown in range in any mode
# (the refused twin, compiled by `refused_twins.sh` in one mode).
variant shift_count 's/&& m < 31u })$/\&\& m < 33u })/'
refuse shift_count \
    "shift_count.cpp:43:12: error [kernel-rejection]: an operation in verified function 'power_of_two' is not shown to have defined behavior: invalid shift count: the count 'k' of '1 << k' is not shown to be at least 0 and less than 32, the width of 'unsigned int'"

# SPEC: ARITH-008
# 255 shifted right by four is 15, which the narrower bound excludes.
variant enumeration_bound 's/^    ensures (result < 16)$/    ensures (result < 12)/'
refuse enumeration_bound \
    "enumeration_bound.cpp:51:39: error [kernel-rejection]: return path 'level_bits path 1' does not satisfy its contract"

# SPEC: EXISTS-005
# The opened witness bounds the quotient, not the quotient less one: zero halves
# to zero, and one less wraps to the greatest value.
variant halving_wraps 's/^    return x \/ 2u;$/    return x \/ 2u - 1u;/'
refuse halving_wraps \
    "halving_wraps.cpp:25:12: error [kernel-rejection]: return path 'halve_even path 1' does not satisfy its contract"

# SPEC: PROOF-012
# A `let` names the premise itself where it states the implication.
variant let_wrong_evidence 's/ = kept(x);$/ = h;/'
refuse let_wrong_evidence \
    "let_wrong_evidence.cpp:69:5: error [proof-failure]: 'h' does not prove what 'k' states"

# SPEC: DEFINEDBEHAVIOR-005, ARITH-014
# A witness exists only where shifting a negative value is defined.
cat > "$run/negative_doubles.cpp" <<'CPP'
law negative_doubles(int x)
    proves (exists (int k) { Eq<int>(-1 << k, -2) });

int main() {
    return 0;
}
CPP
status=0
"$CPPL" -std=c++17 "$run/negative_doubles.cpp" -o "$run/negative_doubles-c++17" > "$run/negative_doubles-c++17.log" 2>&1 ||
    status=$?
[ "$status" -eq 1 ] || fail "the existential before C++20 ended with status $status" "$run/negative_doubles-c++17.log"
[ ! -e "$run/negative_doubles-c++17" ] || fail "a program was produced for the existential before C++20"
grep -qF "negative_doubles.cpp:1:5: error [kernel-rejection]: law 'negative_doubles' is not proven" \
    "$run/negative_doubles-c++17.log" || fail "the existential before C++20 was not refused" "$run/negative_doubles-c++17.log"
grep -qF "status UNRESOLVED" "$run/negative_doubles-c++17.log" ||
    fail "the existential before C++20 was decided" "$run/negative_doubles-c++17.log"
for standard in c++20 c++23 c++26; do
    "$CPPL" "-std=$standard" "$run/negative_doubles.cpp" -o "$run/negative_doubles-$standard" --cppl-trust-report \
        > "$run/negative_doubles-$standard.log" 2>&1 ||
        fail "the existential was not proven at $standard" "$run/negative_doubles-$standard.log"
    grep -Eq '^Laws proven: +1$' "$run/negative_doubles-$standard.log" ||
        fail "the existential is not reported proven at $standard" "$run/negative_doubles-$standard.log"
done

# SPEC: EXISTS-001, ARITH-010, SPECEXPR-002
# A witness owes its body's operations defined. `x` is a witness automation
# tries, and one below the greatest `int` is proven; at the greatest, `y + 1`
# would wrap to the least, and that overflow is undefined, so no witness is
# shown, whether the body is a formal equality or a C++ condition.
cat > "$run/witness_defined.cpp" <<'CPP'
law fits(int x)
    proves (Eq<int>(x, 2147483646) ==> exists (int y) { Eq<int>(y + 1, 2147483647) });
law fits_condition(int x)
    proves (Eq<int>(x, 2147483646) ==> exists (int y) { y + 1 == 2147483647 });

int main() {
    return 0;
}
CPP
"$CPPL" -std=c++20 "$run/witness_defined.cpp" -o "$run/witness_defined" --cppl-trust-report \
    > "$run/witness_defined.log" 2>&1 || fail "a witness in range was not proven" "$run/witness_defined.log"
grep -Eq '^Laws proven: +2$' "$run/witness_defined.log" ||
    fail "the witnesses in range are not reported proven" "$run/witness_defined.log"
sed -e 's/2147483646/2147483647/' -e 's/, 2147483647) })/, -2147483647 - 1) })/' \
    -e 's/== 2147483647 })/== -2147483647 - 1 })/' "$run/witness_defined.cpp" > "$run/witness_wraps.cpp"
grep -c -- '-2147483647 - 1' "$run/witness_wraps.cpp" | { grep -qx 2 && cat > /dev/null; } || fail "the wrapping witnesses were not written"
refuse witness_wraps \
    "witness_wraps.cpp:1:5: error [kernel-rejection]: law 'fits' is not proven" \
    "witness_wraps.cpp:3:5: error [kernel-rejection]: law 'fits_condition' is not proven" \
    "status UNRESOLVED"

echo 'each change to the features used together is refused in every mode, and a mode-dependent witness only where it exists'
