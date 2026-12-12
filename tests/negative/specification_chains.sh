#!/usr/bin/env bash
# SPEC: SPECEXPR-002, ARITH-010, EXPR-016, BOUNDARYEX-001
# The refused twins of fixtures/specification_chains.cpp, and the bound on what
# a specification's connectives may state.
#
# A connective restates its first operand's truth, never that operand's
# requirement, and owes the requirement beside it, so stating a chain more
# compactly leaves every operand owed exactly where C++ evaluates it. Each
# program here has a late operand that divides by zero where it is reached:
# every earlier disjunct fails, or every earlier conjunct holds, or the
# condition selects its arm. The operand compares the quotient with itself, so
# whatever value the core gives a quotient by zero, only its definedness makes
# the contract false. Each is refused for its contract, in every standard;
# their twins in fixtures/specification_chains.cpp, whose late operand is
# never reached, verify.
#
# An equivalence restates both of its operands, so nested equivalences still
# double at every level. A specification whose connective would state more
# than 1048576 nodes is refused by name before it is built
# (`kMaxSpecificationNodes`, compiler/obligations/src/definedness.hpp), never
# by a crash. The programs are written here, so that the sweeps over every
# refused fixture (negative/erasure.sh) stay as they were.
set -euo pipefail
CPPL="$1"
WORK="$3"
mkdir -p "$WORK"
run=$(mktemp -d "$WORK/specification-chains.XXXXXX")

# 3 GiB of address space and 30 s of CPU: far more than a refusal needs, and far
# less than an unbounded specification takes. An instrumented build reserves
# its shadow memory up front and cannot start under an address-space cap, and
# some hosts refuse to set one; there the CPU cap alone bounds each compile.
memory_kib=3145728
if ! (ulimit -v "$memory_kib" && "$CPPL" --cppl-version > /dev/null 2>&1); then
    memory_kib=
fi

capped() {
    (
        if [ -n "$memory_kib" ]; then
            ulimit -v "$memory_kib"
        fi
        ulimit -t 30 2> /dev/null || true
        exec "$@"
    )
}

fail() {
    echo "$1" >&2
    if [ -n "${2:-}" ]; then
        cat "$2" >&2
    fi
    exit 1
}

# refuse <name> <diagnostic>: the program on standard input is refused in
# every standard, as a refusal (status 1, not an abort or a kill), with the
# diagnostic, with no program written and nothing described as proven.
refuse() {
    local name="$1" diagnostic="$2" standard status
    cat > "$run/$name.cpp"
    echo 'int main() { return 0; }' >> "$run/$name.cpp"
    for standard in c++17 c++20 c++23; do
        status=0
        capped "$CPPL" "-std=$standard" --cppl-trust-report "$run/$name.cpp" -o "$run/$name" \
            > "$run/$name.log" 2>&1 || status=$?
        [ "$status" -eq 1 ] || fail "$name ($standard) ended with status $status, which is not a refusal" "$run/$name.log"
        [ ! -e "$run/$name" ] || fail "a program was produced for $name ($standard)"
        if grep -qE 'PROVEN|C\+\+L Trust Report' "$run/$name.log"; then
            fail "$name ($standard) was described as proven" "$run/$name.log"
        fi
        if grep -qE 'bad_alloc|internal error|terminate called' "$run/$name.log"; then
            fail "$name ($standard) crashed rather than being refused" "$run/$name.log"
        fi
        grep -qF -- "$diagnostic" "$run/$name.log" ||
            fail "$name ($standard) was not refused with: $diagnostic" "$run/$name.log"
    done
}

unsatisfied='does not satisfy its contract'

# Every earlier disjunct fails, so the last divides by zero.
refuse reached_disjunct "$unsatisfied" <<'CPP'
verified int reached_disjunct()
    ensures (result == 0 || result == 1 || result == 2 || result == 3 || result == 4 || result == 5 || result == 6 || result == 7 || result == 8 || result == 9 || result == 10 || result == 11 || result == 12 || result == 13 || result == 14 || result == 15 || result == 16 || result == 17 || 100 / (result - 18) == 100 / (result - 18))
{
    return 18;
}
CPP

# Every earlier conjunct holds, so the last divides by zero.
refuse reached_conjunct "$unsatisfied" <<'CPP'
verified int reached_conjunct()
    ensures ((result <= 18 && result <= 19 && result <= 20 && result <= 21 && result <= 22 && result <= 23 && result <= 24 && result <= 25 && result <= 26 && result <= 27 && result <= 28 && result <= 29 && result <= 30 && result <= 31 && result <= 32 && result <= 33 && result <= 34 && result <= 35 && 100 / (result - 18) == 100 / (result - 18)) || result == 19)
{
    return 18;
}
CPP

# The disjunction selects the conjunct that divides by zero.
refuse reached_alternative "$unsatisfied" <<'CPP'
verified int reached_alternative()
    ensures (((result == 18 || result == 20) && 100 / (result - 18) == 100 / (result - 18)) || result == 19)
{
    return 18;
}
CPP

# The condition selects the arm that divides by zero.
refuse reached_arm "$unsatisfied" <<'CPP'
verified int reached_arm()
    ensures (result > 17 ? 100 / (result - 18) == 100 / (result - 18) : result == 18)
{
    return 18;
}
CPP

# Twenty-three nested equivalences in a loop invariant: each level doubles what
# the one beneath it states, so the invariant is refused at the level that
# passes the bound.
refuse nested_equivalences \
    "error [unsupported-semantics]: verified function 'nested' cannot be stated to the formal core: its '<->' is not stated: owing each operand's definedness where C++ evaluates it, the specification would state more than 1048576 nodes, and it is refused rather than built; state it as several smaller clauses" <<'CPP'
verified int nested(int x)
    expects (x >= 0 && x < 100)
    ensures (result == 1)
{
    int i = 0;
    while (i < 1)
        invariant (i >= 0 && i <= 1 && (((((((((((((((((((((((x + 1 > 0 <-> x + 2 > 0) <-> x + 3 > 0) <-> x + 4 > 0) <-> x + 5 > 0) <-> x + 6 > 0) <-> x + 7 > 0) <-> x + 8 > 0) <-> x + 9 > 0) <-> x + 10 > 0) <-> x + 11 > 0) <-> x + 12 > 0) <-> x + 13 > 0) <-> x + 14 > 0) <-> x + 15 > 0) <-> x + 16 > 0) <-> x + 17 > 0) <-> x + 18 > 0) <-> x + 19 > 0) <-> x + 20 > 0) <-> x + 21 > 0) <-> x + 22 > 0) <-> x + 23 > 0) <-> x + 24 > 0))
        decreases (static_cast<unsigned>(1 - i))
    {
        i += 1;
    }
    return i;
}
CPP

echo 'late operands undefined where reached are refused, and a specification past the bound is refused by name'
