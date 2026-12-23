#!/usr/bin/env bash
# Proof bindings (RFC 0061). `let h : P = e;` and `let h : P = { ... }`
# establish a written proposition, and `let h = e;` binds the one
# `e` establishes, computed from the evidence and checked by the kernel exactly
# as a stated one is. The proof syntax is erased, and the remaining program is
# the ordinary C++ program, compiled in every supported language mode.
set -euo pipefail

CPPL="$1"
FIXTURES="$2"
WORK="$3"

mkdir -p "$WORK"
run=$(mktemp -d "$WORK/proof-bindings.XXXXXX")

# SPEC: PROOF-017, PROOF-018, PROOF-012, PROOF-016
for standard in c++17 c++20 c++23 c++26; do
    binary="$run/proof_bindings_$standard"
    report="$run/proof_bindings_$standard.report"
    "$CPPL" "-std=$standard" "$FIXTURES/proof_bindings.cpp" -o "$binary" --cppl-trust-report > "$report"

    # Nine Laws by written proofs, three of them relative to the trusted Laws
    # their bindings name, two by automation, and nine proof declarations, none
    # supposed.
    grep -Eq "^Laws proven: +11$" "$report"
    grep -Eq "^ +by a written proof: +9$" "$report"
    grep -Eq "^ +relative to trusted laws: +3$" "$report"
    grep -Eq "^Proof declarations proven: +9$" "$report"
    grep -Eq "^Laws trusted: +2$" "$report"
    grep -Eq "^Unresolved obligations: +0$" "$report"
    grep -Eq "^Trusted external axioms: +2$" "$report"
    grep -Eq "^Assumption-free claims: +17$" "$report"

    output=$("$binary")
    if [ "$output" != "41" ]; then
        echo "expected the verified program to print 41, got '$output'" >&2
        exit 1
    fi
done

# SPEC: PROOF-013, PROOF-014
# What a binding names is what the proof uses: without the rewrites by the
# bound facts, neither the Law nor the induction is proven.
sed -e 's/^    rewrite z;$//' -e 's/^            rewrite next;$//' "$FIXTURES/proof_bindings.cpp" > "$run/without_use.cpp"
if "$CPPL" -std=c++20 "$run/without_use.cpp" -o "$run/without_use" > "$run/without_use.log" 2>&1; then
    echo "the laws were proven without what their bindings established" >&2
    exit 1
fi
grep -q "kernel-rejection" "$run/without_use.log"

# The erased program keeps no trace of the bindings: up to the blanks erasure
# leaves, it is the program with every Law and proof declaration removed.
"$CPPL" -std=c++20 "$FIXTURES/proof_bindings.cpp" -o "$run/erased" "--cppl-emit-projection=$run/runtime.cpp" > /dev/null
mkdir -p "$run/plain"
awk '
/^\/\// { next }
/^(trusted law|law|proof) [a-z_]+\(/ { skip = 1; body = 0 }
skip {
    if ($0 ~ /^\{/) body = 1
    if ((body && $0 ~ /^\}/) || (!body && $0 ~ /\);$/)) skip = 0
    next
}
{ print }' "$FIXTURES/proof_bindings.cpp" > "$run/plain/proof_bindings.cpp"
if grep -qE '^ *let [a-z_]+ |^(law|proof|trusted law) ' "$run/plain/proof_bindings.cpp"; then
    echo "the plain program still declares proofs" >&2
    exit 1
fi
"$CPPL" -std=c++20 "$run/plain/proof_bindings.cpp" -o "$run/plain/program" \
    "--cppl-emit-projection=$run/plain/runtime.cpp" > /dev/null
grep -q 'const proof recorded{40u};' "$run/runtime.cpp"
if grep -qE '^ *let [a-z_]+ |identity_at_zero_holds|steps\(' "$run/runtime.cpp"; then
    echo "a proof binding survived erasure" >&2
    exit 1
fi
grep -v '^#' "$run/runtime.cpp" | tr -d ' \n' > "$run/erased.text"
grep -v '^#' "$run/plain/runtime.cpp" | tr -d ' \n' > "$run/plain.text"
if ! cmp -s "$run/erased.text" "$run/plain.text"; then
    echo "the erased program differs from the program without proofs" >&2
    exit 1
fi

# SPEC: PROOF-019, PROOF-013, INDUCT-005
# Value bindings name terms that the statements after them read, in every
# language mode, and the program they leave is the ordinary one.
for standard in c++17 c++20 c++23 c++26; do
    binary="$run/value_bindings_$standard"
    report="$run/value_bindings_$standard.report"
    "$CPPL" "-std=$standard" "$FIXTURES/value_bindings.cpp" -o "$binary" --cppl-trust-report > "$report"
    grep -Eq "^Laws proven: +5$" "$report"
    grep -Eq "^ +by a written proof: +3$" "$report"
    grep -Eq "^Proof declarations proven: +7$" "$report"
    grep -Eq "^Unresolved obligations: +0$" "$report"
    grep -Eq "^Assumption-free claims: +12$" "$report"
    output=$("$binary")
    if [ "$output" != "41" ]; then
        echo "expected the program with value bindings to print 41, got '$output'" >&2
        exit 1
    fi
done

# A value binding reaches the certificate only through the propositions that
# read it: with every value written in its place instead, the evidence is the
# same up to positions and obligation identities.
"$CPPL" -std=c++20 -fsyntax-only "$FIXTURES/value_bindings.cpp" "--cppl-emit-evidence=$run/bound.ev" > /dev/null
"$CPPL" -std=c++20 -fsyntax-only "$FIXTURES/value_bindings_written.cpp" "--cppl-emit-evidence=$run/written.ev" > /dev/null
strip_positions() {
    sed -E -e 's/\(at [0-9]+:[^ ]+ [0-9]+ [0-9]+\)//g' -e 's/\(obligation [0-9]+:[0-9a-f]+/(obligation/g' "$1"
}
if ! cmp -s <(strip_positions "$run/bound.ev") <(strip_positions "$run/written.ev"); then
    echo "a value binding changed the evidence beyond the propositions that read it" >&2
    exit 1
fi

# What a proposition reads is the value itself: with another value, the same
# proofs are not proven.
sed -e 's/let next : @Z = b + 1;/let next : @Z = b + 2;/' \
    -e 's/let previous : @N = k \* pred;/let previous : @N = k * n;/' \
    "$FIXTURES/value_bindings.cpp" > "$run/other_values.cpp"
if "$CPPL" -std=c++20 "$run/other_values.cpp" -o "$run/other_values" > "$run/other_values.log" 2>&1; then
    echo "the proofs held of values their bindings do not name" >&2
    exit 1
fi
grep -q "other_values.cpp:28:5: error \[proof-failure\]: 'moved' does not prove what proof 'shifted_holds' claims" \
    "$run/other_values.log"
grep -qF "it establishes Eq<z>(add_wrap:z(#1, 1:z), add_wrap:z(#0, 2:z))" "$run/other_values.log"
grep -q "'n' is not in scope inside the arms of its own induction" "$run/other_values.log"

# Erased, the program is the one without Laws and proofs, up to blanks.
"$CPPL" -std=c++20 "$FIXTURES/value_bindings.cpp" -o "$run/values_erased" \
    "--cppl-emit-projection=$run/values_runtime.cpp" > /dev/null
awk '
/^\/\// { next }
/^(trusted law|law|proof) [a-z_]+\(/ { skip = 1; body = 0 }
skip {
    if ($0 ~ /^\{/) body = 1
    if ((body && $0 ~ /^\}/) || (!body && $0 ~ /\);$/)) skip = 0
    next
}
{ print }' "$FIXTURES/value_bindings.cpp" > "$run/plain/value_bindings.cpp"
"$CPPL" -std=c++20 "$run/plain/value_bindings.cpp" -o "$run/plain/values_program" \
    "--cppl-emit-projection=$run/plain/values_runtime.cpp" > /dev/null
if grep -qE '^ *let [a-z_]+ |@Z|@N|@Seq' "$run/values_runtime.cpp"; then
    echo "a value binding survived erasure" >&2
    exit 1
fi
grep -v '^#' "$run/values_runtime.cpp" | tr -d ' \n' > "$run/values_erased.text"
grep -v '^#' "$run/plain/values_runtime.cpp" | tr -d ' \n' > "$run/values_plain.text"
if ! cmp -s "$run/values_erased.text" "$run/values_plain.text"; then
    echo "the erased program with value bindings differs from the program without proofs" >&2
    exit 1
fi

echo "proof bindings establish and name propositions, the kernel checks each, and they erase completely"
