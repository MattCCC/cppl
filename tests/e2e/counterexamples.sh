#!/usr/bin/env bash
# Claims that hold up to the edge of their types are proven, run, and get no
# counterexample: there is none to find (SPEC.md CEX-001, CEX-002). Their
# refused halves, one step past the edge, are in negative/counterexamples.sh.
set -euo pipefail

CPPL="$1"
FIXTURES="$2"
WORK="$3"

mkdir -p "$WORK"
run=$(mktemp -d "$WORK/counterexamples.XXXXXX")

fail() {
    echo "$1" >&2
    exit 1
}

fixture="$FIXTURES/counterexamples.cpp"
"$CPPL" -std=c++20 "$fixture" -o "$run/counterexamples" > "$run/build.log" 2>&1 || {
    cat "$run/build.log" >&2
    fail "the claims at the edge were refused"
}
"$run/counterexamples" || fail "the program does not compute what its contracts state"
if grep -q "note: counterexample:" "$run/build.log"; then
    cat "$run/build.log" >&2
    fail "a counterexample was reported for a claim that holds"
fi

# Every obligation is proven, none trusted or unresolved, and nothing written.
"$CPPL" prove -std=c++20 "$fixture" -o "$run/proved" > "$run/prove.out" 2> "$run/prove.err" || {
    cat "$run/prove.err" >&2
    fail "'cppl prove' refused the claims at the edge"
}
[ ! -e "$run/proved" ] || fail "'cppl prove' wrote a program"
grep -qx "8 obligations: 8 PROVEN, 0 TRUSTED, 0 UNRESOLVED" "$run/prove.out" || {
    cat "$run/prove.out" >&2
    fail "not every obligation at the edge is proven"
}
for claim in "law proposition 'successor_of_a_value_below_max_is_larger'" \
    "operation has defined behavior 'below_max_plus_one'" "operation has defined behavior 'sum_of_small'" \
    "operation has defined behavior 'ratio'"; do
    grep -q ": PROVEN $claim \[obligation [0-9a-f]\{16\}\]" "$run/prove.out" || fail "$claim is not reported PROVEN"
done

"$CPPL" explain -std=c++20 "$fixture" > "$run/explain.out" 2> "$run/explain.err" || fail "'cppl explain' failed"
grep -qx "nothing to explain: 8 obligations were verified, and none is unproven" "$run/explain.out" ||
    fail "'cppl explain' found something to explain in claims that are proven"

# The accepted halves of the claims about a member, a loop's state and a call.
names="$FIXTURES/counterexample_names.cpp"
"$CPPL" -std=c++20 "$names" -o "$run/names" > "$run/names.log" 2>&1 || {
    cat "$run/names.log" >&2
    fail "the claims about members, loops and calls were refused"
}
"$run/names" || fail "the named program does not compute what its contracts state"
"$CPPL" prove -std=c++20 "$names" > "$run/names.out" 2> "$run/names.err" || fail "'cppl prove' refused $names"
grep -Eqx "[0-9]+ obligations: [0-9]+ PROVEN, 0 TRUSTED, 0 UNRESOLVED" "$run/names.out" ||
    fail "not every claim about members, loops and calls is proven"

# The accepted halves of the claims about every object and about a set of them.
objects="$FIXTURES/counterexample_objects.cpp"
"$CPPL" prove -std=c++20 "$objects" > "$run/objects.out" 2> "$run/objects.err" || {
    cat "$run/objects.err" >&2
    fail "the claims about every object were refused"
}
grep -Eqx "[0-9]+ obligations: [0-9]+ PROVEN, 0 TRUSTED, 0 UNRESOLVED" "$run/objects.out" ||
    fail "not every claim about objects is proven"

echo "claims at the edge of their types are proven, and no counterexample is reported for them"
