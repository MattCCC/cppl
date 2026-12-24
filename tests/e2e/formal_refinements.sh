#!/usr/bin/env bash
# SPEC: REFINE-001, REFINE-003
#
# A refinement predicate is a specification expression (GRAMMAR.md 14): `Eq`,
# an implication, a biconditional and a quantifier may each restrict a
# refinement, a refinement may refine one, and a member may have one. Every
# value entering one is proven to satisfy its predicate, every use of one rests
# on what the predicate states, and existential results require witnesses. The
# erased program declares each as its base type and computes the same values.
# The refused counterparts are `negative/formal_refinements.sh`.
set -euo pipefail

CPPL="$1"
WORK="$3"
CLANG="$4"
mkdir -p "$WORK"
run=$(mktemp -d "$WORK/formal-refinements.XXXXXX")

fail() {
    echo "$1" >&2
    [ -z "${2:-}" ] || cat "$2" >&2
    exit 1
}

cat > "$run/formal.cpp" <<'CPP'
#include <cstdio>

type Four = unsigned where (Eq<unsigned>(self, 4u));
type OutsideGap = int where (self > 10 ==> self > 20);
type Iff = int where (self > 0 <==> self >= 1);
type Below = unsigned where (forall (unsigned y) { y < self ==> y < 100u });
type Even = unsigned where (exists (unsigned h) { Eq<unsigned>(self, h + h) && h < 1000u });
type SmallFour = Four where (self < 10u);

verified Four four() {
    return 4u;
}

verified unsigned from_four(Four x)
    ensures (result == 4u)
{
    return x;
}

verified unsigned through_four()
    ensures (result == 4u)
{
    Four local = 4u;
    return from_four(local);
}

verified SmallFour small_four() {
    return 4u;
}

// Five is outside the gap the implication excludes: it is not above 10.
verified OutsideGap five() {
    return 5;
}

verified OutsideGap thirty() {
    return 30;
}

verified int from_gap(OutsideGap x)
    expects (x > 10)
    ensures (result > 20)
{
    return x;
}

verified Iff one() {
    return 1;
}

verified int from_iff(Iff x)
    expects (x > 0)
    ensures (result >= 1)
{
    return x;
}

verified Below below_fifty() {
    return 50u;
}

// The witness for the unchanged even_four claim is now constructed by
// inversion of the repeated sum. Its bound is checked in the same proof.
verified Even even_four() {
    return 4u;
}

verified unsigned from_even(Even e)
    ensures (result == e)
{
    return e;
}

struct Holder {
    Four value;
};

verified unsigned holder_value(Holder h)
    ensures (result == 4u)
{
    return h.value;
}

verified unsigned holder_four()
    ensures (result == 4u)
{
    Holder h{four()};
    return holder_value(h);
}

int main() {
    std::printf("%u %u %u %d %d %d %d %u %u %u\n", four(), through_four(), small_four(), five(), thirty(),
                from_gap(thirty()), from_iff(one()), below_fifty(), from_even(6u), holder_four());
    return even_four() == 4u ? 0 : 1;
}
CPP

expected="4 4 4 5 30 30 1 50 6 4"
for standard in c++17 c++20 c++23 c++26; do
    report="$run/report.$standard"
    "$CPPL" "-std=$standard" "$run/formal.cpp" -o "$run/verified.$standard" --cppl-trust-report \
        "--cppl-emit-projection=$run/runtime.$standard.cpp" > "$report" 2> "$run/verify.$standard.log" ||
        fail "the formal refinements were refused in $standard" "$run/verify.$standard.log"

    # SPEC: REFINE-003, REFINE-020
    for line in '^Function contracts proven: +14$' '^Call preconditions proven: +2$' '^Unresolved obligations: +0$' \
        '^Trusted solvers: +0$' '^Trusted external axioms: +0$'; do
        grep -Eq "$line" "$report" || fail "the $standard report does not state: $line" "$report"
    done
    output=$("$run/verified.$standard")
    [ "$output" = "$expected" ] || fail "the program verified in $standard printed '$output', not '$expected'"

    # SPEC: ERASE-003
    # Each refinement is its base type at run time; no predicate is left.
    for alias in 'using Four = unsigned;' 'using OutsideGap = int;' 'using Iff = int;' 'using Below = unsigned;' \
        'using Even = unsigned;' 'using SmallFour = Four;'; do
        grep -Fq -- "$alias" "$run/runtime.$standard.cpp" || fail "the erased program does not declare: $alias"
    done
    if sed -n '/^using Four = unsigned;/,$p' "$run/runtime.$standard.cpp" | { grep -Eq '\b(forall|exists|Eq<|where)\b|->' && cat > /dev/null; }; then
        fail "a predicate survived erasure in $standard" "$run/runtime.$standard.cpp"
    fi
    "$CLANG" "-std=$standard" -x c++-cpp-output -pedantic-errors -Werror "$run/runtime.$standard.cpp" \
        -o "$run/erased.$standard" 2> "$run/erase.$standard.log" ||
        fail "the erased program does not compile in $standard" "$run/erase.$standard.log"
    erased=$("$run/erased.$standard")
    [ "$erased" = "$expected" ] || fail "the erased program printed '$erased' in $standard, not '$expected'"
done
echo 'formal refinement predicates are proven where values enter them, used where they are taken in, and erased'
