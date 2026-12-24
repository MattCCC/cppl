#!/usr/bin/env bash
# cppl-format --check exits 0 on canonical input and nonzero on misformatted
# input, and -i rewrites misformatted input in place to exactly the canonical
# form --check then accepts (the CLI surface of compiler/formatter, the same
# engine cppl-lsp's textDocument/formatting uses).
set -euo pipefail

CPPL_FORMAT="$1"
FIXTURES="$2"
WORK="$3"

mkdir -p "$WORK"
run=$(mktemp -d "$WORK/format_check.XXXXXX")

# Every committed fixture must already be canonical. Checking the whole corpus
# rather than one file is what makes the fixtures a regression test for the
# formatter: a change that starts corrupting a construct now fails here instead
# of being noticed only when someone runs `-i` and reads the diff.
#
# `negative/` is excluded on purpose. Those fixtures are deliberately malformed
# -- wrong clause order, unterminated constructs -- and pin the diagnostics the
# compiler must produce for them. The formatter would canonicalize exactly the
# defect under test (it reorders a law's `decreases` after its `proves`), so
# they are held byte-for-byte as written.
#
# `erasure_lines.cpp` is excluded by name. It breaks each construct over several
# lines to observe that erasure keeps them all (SPEC.md ERASE-005), its
# refinements too, which fit on one and which the formatter would join.
uncanonical=""
for fixture in "$FIXTURES"/*.cpp "$FIXTURES"/include/*.hpp "$FIXTURES"/equivalence/*.cpp \
    "$FIXTURES"/equivalence/tampered/*.cpp "$FIXTURES"/cross_tu/*.cpp "$FIXTURES"/cross_tu/*.hpp; do
    [ -e "$fixture" ] || continue
    [ "$fixture" != "$FIXTURES/erasure_lines.cpp" ] || continue
    if ! "$CPPL_FORMAT" --check "$fixture" > /dev/null 2>&1; then
        uncanonical="$uncanonical $fixture"
    fi
done
if [ -n "$uncanonical" ]; then
    echo "these committed fixtures are not in canonical form:" >&2
    for fixture in $uncanonical; do
        echo "  $fixture" >&2
    done
    echo "run: cppl-format -i <file>" >&2
    exit 1
fi

# A deliberately misformatted copy must be rejected...
cat > "$run/misformatted.cpp" <<'EOF'
law bounded(unsigned x) expects (x < 10u) proves (x + 1u <= 10u);
verified int f(int x) ensures (result >= 0) {
    return x;
}
type NonNegative = int where (self >= 0);
EOF

if "$CPPL_FORMAT" --check "$run/misformatted.cpp"; then
    echo "expected --check to reject misformatted input" >&2
    exit 1
fi

# ...and named, with every other file that is, a line each on standard error.
echo 'type  Positive = int where (self > 0);' > "$run/spaced.cpp"
echo 'type Positive = int where (self > 0);' > "$run/canonical.cpp"
if "$CPPL_FORMAT" --check "$run/misformatted.cpp" "$run/canonical.cpp" "$run/spaced.cpp" \
    > "$run/check.out" 2> "$run/check.err"; then
    echo "expected --check to reject two of three files" >&2
    exit 1
fi
printf "cppl-format: '%s' is not formatted\n" "$run/misformatted.cpp" "$run/spaced.cpp" > "$run/named.err"
if [ -s "$run/check.out" ] || ! diff "$run/named.err" "$run/check.err" >&2; then
    echo "expected --check to name the two files that are not formatted and nothing else" >&2
    exit 1
fi

# ...and -i must rewrite it to something --check then accepts.
"$CPPL_FORMAT" -i "$run/misformatted.cpp"
if ! "$CPPL_FORMAT" --check "$run/misformatted.cpp"; then
    echo "expected --check to accept the file after -i" >&2
    exit 1
fi

# The refinement's inline `where` clause must survive untouched.
if ! grep -Fq 'type NonNegative = int where (self >= 0);' "$run/misformatted.cpp"; then
    echo "expected the refinement 'where' clause to remain inline" >&2
    exit 1
fi

# Formatting an already-canonical file a second time must be a no-op
# (idempotency, enforced at the CLI surface).
cp "$run/misformatted.cpp" "$run/misformatted.cpp.bak"
"$CPPL_FORMAT" -i "$run/misformatted.cpp"
if ! diff -q "$run/misformatted.cpp.bak" "$run/misformatted.cpp" > /dev/null; then
    echo "expected a second -i pass to be a no-op" >&2
    exit 1
fi

# GRAMMAR.md 3.1, 29 and 49: the connectives `==>` and `<==>` and a match
# arm's `=>` reach clang-format as adjacent C++ tokens. A layout never parts
# them, in a clause, in a mathematical declaration or in a contract, so the
# formatted unit states the propositions the written one did.
cat > "$run/connectives.cpp" <<'EOF'
law prop_compose(@Prop P, @Prop Q, @Prop R) expects((P==>Q) && (Q==>R)) proves(P==>R);
law prop_same(@Prop P, @Prop Q) expects(P<==>Q) proves(Q<==>P);
@inductive Color { red; green; blue; }
@def flip(Color c) : Color = match (c) { red=>blue, green=>green, blue=>red };
law same_order(unsigned a, unsigned b) expects(a<b) proves((a<b)<==>(b>a));
verified bool implies(bool a, bool b) ensures(result==>(a||b)) { return a || b; }
EOF
"$CPPL_FORMAT" -i "$run/connectives.cpp"
for expected in 'expects ((P ==> Q) && (Q ==> R))' 'proves (P ==> R);' 'expects (P <==> Q)' 'proves (Q <==> P);' \
    'red => blue, green => green, blue => red' 'proves ((a < b) <==> (b > a));' 'ensures (result ==> (a || b))'; do
    if ! grep -Fq "$expected" "$run/connectives.cpp"; then
        echo "expected '$expected' after formatting:" >&2
        cat "$run/connectives.cpp" >&2
        exit 1
    fi
done
if grep -Eq '== >|= >|<= =' "$run/connectives.cpp"; then
    echo "formatting parted a C++L connective:" >&2
    cat "$run/connectives.cpp" >&2
    exit 1
fi
cp "$run/connectives.cpp" "$run/connectives.cpp.bak"
"$CPPL_FORMAT" -i "$run/connectives.cpp"
if ! diff -q "$run/connectives.cpp.bak" "$run/connectives.cpp" > /dev/null; then
    echo "expected a second -i pass over the connectives to be a no-op" >&2
    exit 1
fi

echo "cppl-format --check/-i behave correctly and are idempotent"
