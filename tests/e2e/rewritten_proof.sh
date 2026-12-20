#!/usr/bin/env bash
# Equalities used to transform a goal. Equality substitution is a kernel rule,
# the kernel derives the transformed proposition itself, the proof syntax is
# erased, and the remaining program is compiled and runs.
set -euo pipefail

CPPL="$1"
FIXTURES="$2"
WORK="$3"
CLANG="$4"

mkdir -p "$WORK"
run=$(mktemp -d "$WORK/rewritten.XXXXXX")

binary="$run/rewritten_proof"
report="$run/rewritten_proof.report"

# SPEC: EQ-007
"$CPPL" -std=c++17 "$FIXTURES/rewritten_proof.cpp" -o "$binary" --cppl-trust-report > "$report"

# Five laws, every one closed by the evidence the author wrote. Four of them
# need the premise to be used rather than merely named, so none of them was
# provable before equality substitution existed.
grep -Eq "^Laws proven: +5$" "$report"
grep -Eq "^ +by a written proof: +5$" "$report"
grep -Eq "^Unresolved obligations: +0$" "$report"
grep -Eq "^Laws trusted: +0$" "$report"
grep -Eq "^Trusted external axioms: +0$" "$report"

output=$("$binary")
if [ "$output" != "41" ]; then
    echo "expected the verified program to print 41, got '$output'" >&2
    exit 1
fi

# Removing the rewrite must lose the proof: the kernel, not the elaborator, is
# what the transformed goal has to satisfy.
sed 's/^    rewrite h;$//' "$FIXTURES/rewritten_proof.cpp" > "$run/without_rewrite.cpp"
if "$CPPL" -std=c++17 "$run/without_rewrite.cpp" -o "$run/without_rewrite" \
        > "$run/without_rewrite.log" 2>&1; then
    echo "the same laws were proven without their rewrites" >&2
    exit 1
fi
grep -q "kernel-rejection" "$run/without_rewrite.log"

# The same unit, under each target standard the compiler supports.
for standard in c++20 c++23 c++26; do
    "$CPPL" "-std=$standard" "$FIXTURES/rewritten_proof.cpp" \
        -o "$run/rewritten_proof_$standard" --cppl-trust-report > "$run/report_$standard"
    grep -Eq "^ +by a written proof: +5$" "$run/report_$standard"
    "$run/rewritten_proof_$standard" > /dev/null
done

# SPEC: EQ-002, EQ-005, EQ-007, PROOF-002. Inferred equalities are
# checked in either direction, including inside the body of a quantifier.
for standard in c++17 c++20 c++23 c++26; do
    "$CPPL" "-std=$standard" "$FIXTURES/oriented_equalities.cpp" -o "$run/chain" \
        --cppl-trust-report "--cppl-emit-projection=$run/chain.cpp" > "$run/report"
    grep -Eq '^Laws proven: +14$' "$run/report"
    grep -Eq '^Function contracts proven: +1$' "$run/report"
    grep -Eq '^Unresolved obligations: +0$' "$run/report"
    grep -Eq '^Trust-dependent claims: +0$' "$run/report"
    grep -Fq 'return c % 71u;' "$run/chain.cpp"
    if grep -Eq '\b(verified|law|proves|expects|forall|ensures|assert|alternating)\b' "$run/chain.cpp"; then
        exit 1
    fi
    "$run/chain"
    "$CLANG" "-std=$standard" -x c++-cpp-output -pedantic-errors -Werror "$run/chain.cpp" -o "$run/native"
    "$run/native"
done

# SPEC: EQ-003, EQ-007, DEFINEDBEHAVIOR-001. A cycle can be consistent.
# An omitted link, a changed binder or a signed overflow cannot be assumed away.
reject_chain() {
    local name="$1" pattern="$2"
    cat > "$run/$name.cpp"
    if "$CPPL" -std=c++20 "$run/$name.cpp" -c -o "$run/$name.o" > "$run/$name.err" 2>&1; then
        echo "accepted invalid rewrite $name" >&2
        exit 1
    fi
    test ! -e "$run/$name.o"
    grep -Eq "$pattern" "$run/$name.err" || { head -10 "$run/$name.err" >&2; exit 1; }
}
reject_chain missing "law 'missing' is not proven" <<'CPP'
law missing(unsigned x, unsigned y, unsigned a, unsigned b, unsigned c)
    expects (x*y+1u == a && b*y+1u == c)
    proves (c % 71u == (((y*x+1u)*y+1u)*y+1u) % 71u);
CPP
reject_chain cyclic "law 'cyclic' is not proven" <<'CPP'
law cyclic(unsigned x, unsigned y)
    expects (x*x == y && y*y == x)
    proves (x == 0u);
CPP
reject_chain binder "law 'binder' is not proven" <<'CPP'
law binder(unsigned x, unsigned y, unsigned a, unsigned b)
    expects (x*y+1u == a && a*y+1u == b)
    proves (forall (unsigned t) { b % 17u == ((t*y+1u)*y+1u) % 17u });
CPP
reject_chain overflow "defined behavior|overflow" <<'CPP'
verified int overflow(int x) ensures (result == x) { int y = x + 1; return y - 1; }
CPP

echo "equalities transform goals, the kernel derives the result, and the program runs"
