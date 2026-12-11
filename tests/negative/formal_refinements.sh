#!/usr/bin/env bash
# SPEC: REFINE-001, REFINE-003
#
# A refinement predicate is a specification expression (GRAMMAR.md 14), so it
# may be formal: `Eq`, an implication, a biconditional, a quantifier. Each
# program here states such a refinement and claims what its predicate does not
# give, or states one this implementation cannot use; each is refused with its
# exact diagnostic, writes no program and is never described as proven. None
# reaches Clang as an error about a lambda the projection made. The accepted
# counterparts are `e2e/formal_refinements.sh`.
set -euo pipefail

CPPL="$1"
WORK="$3"
mkdir -p "$WORK"
run=$(mktemp -d "$WORK/formal-refinements.XXXXXX")

fail() {
    echo "$1" >&2
    [ -z "${2:-}" ] || cat "$2" >&2
    exit 1
}

# refuse <name> <standards> <diagnostic>...: the program on standard input,
# after the shared refinements, refused in each standard with every diagnostic.
refuse() {
    local name="$1" standards="$2"
    shift 2
    {
        printf '%s\n\n' "$types"
        cat
        printf '\nint main() {\n    return 0;\n}\n'
    } > "$run/$name.cpp"
    local standard status diagnostic log
    for standard in $standards; do
        log="$run/$name.$standard.log"
        status=0
        "$CPPL" "-std=$standard" --cppl-trust-report "$run/$name.cpp" -o "$run/$name.$standard" > "$log" 2>&1 ||
            status=$?
        [ "$status" -ne 0 ] || fail "$name was accepted in $standard" "$log"
        [ ! -e "$run/$name.$standard" ] || fail "a program was produced for $name in $standard"
        if grep -qE "PROVEN|C\+\+L Trust Report" "$log"; then
            fail "$name was described as proven in $standard" "$log"
        fi
        if grep -qiE "lambda|cannot be used prior to|deduced type" "$log"; then
            fail "$name reached Clang as a projection error in $standard" "$log"
        fi
        for diagnostic in "$@"; do
            grep -qF -- "$diagnostic" "$log" || fail "$name was not refused in $standard with: $diagnostic" "$log"
        done
    done
}

contract() {
    echo "verified function '$1' does not satisfy its contract"
}
refined="this value is not shown to satisfy refinement type"

types='type Four = unsigned where (Eq<unsigned>(self, 4u));
type OutsideGap = int where (self > 10 -> self > 20);
type Iff = int where (self > 0 <-> self >= 1);
type Below = unsigned where (forall (unsigned y) { y < self -> y < 100u });
type Even = unsigned where (exists (unsigned h) { Eq<unsigned>(self, h + h) && h < 1000u });
type Multiple(unsigned k) = unsigned where (exists (unsigned m) { Eq<unsigned>(self, k * m) && m < 10u });
type SmallFour = Four where (self < 3u);'

# SPEC: REFINE-003, REFINE-020
# A value enters a formal refinement only where its predicate is proven, and a
# formal refinement gives only what its predicate states.
refuse wrong_claims "c++17 c++20 c++23" \
    "$(contract five_as_four)" "$(contract fifteen)" "$(contract two_hundred)" "$(contract three)" \
    "$(contract four_of_three)" "$(contract layered)" "$(contract unchecked_gap)" "$(contract from_four_wrong)" \
    "$(contract from_gap_wrong)" "$(contract from_iff_wrong)" "$(contract from_below_wrong)" \
    "$refined 'Four'" "call-site precondition for 'passed -> from_four' is not proven" <<'CPP'
verified Four five_as_four() {
    return 5u;
}

// 15 is above 10 and not above 20: the gap the implication excludes.
verified OutsideGap fifteen() {
    return 15;
}

verified Below two_hundred() {
    return 200u;
}

verified Even three() {
    return 3u;
}

verified Multiple<3u> four_of_three() {
    return 4u;
}

// A refinement of a formal refinement owes both predicates.
verified SmallFour layered() {
    return 4u;
}

verified OutsideGap unchecked_gap(int x)
    expects (x > 10)
{
    return x;
}

verified unsigned from_four(Four x)
    ensures (result == 4u)
{
    return x;
}

verified unsigned from_four_wrong(Four x)
    ensures (result == 5u)
{
    return x;
}

verified int from_gap_wrong(OutsideGap x)
    expects (x > 10)
    ensures (result < 20)
{
    return x;
}

verified int from_iff_wrong(Iff x)
    expects (x > 0)
    ensures (result < 1)
{
    return x;
}

verified unsigned from_below_wrong(Below b)
    expects (b > 0u)
    ensures (result >= 100u)
{
    return b - 1u;
}

verified unsigned assigned(Four x)
    ensures (result == 4u)
{
    x = 6u;
    return 4u;
}

verified unsigned passed()
    ensures (result == 4u)
{
    return from_four(7u);
}
CPP

# SPEC: REFINE-003, EDGECASE-039
# An existential is established only by a witness: a value its predicate holds
# of is still refused where nothing supplies one, with the kernel's reason, and
# not with an error about the lambda the projection made.
refuse existential "c++17 c++20" "$(contract even_four)" \
    "an existential goal is established only by a witness" <<'CPP'
verified Even even_four() {
    return 4u;
}
CPP

# SPEC: REFINE-003, DEFINEDBEHAVIOR-001
# A predicate owes its own definedness: one undefined at some value of its
# bound variable, or at every one, establishes nothing.
refuse undefined_predicates "c++17 c++20" "$(contract zero)" "$(contract divided)" <<'CPP'
type Wraps = int where (forall (int y) { y + 1 > y });
type DivZero = unsigned where (exists (unsigned d) { Eq<unsigned>(self, 10u / (d - d)) });

verified Wraps zero() {
    return 0;
}

verified DivZero divided() {
    return 0u;
}
CPP

# SPEC: REFINE-001, STDMODEL-016
# `readable` and `writable` state storage permission, which is no property of
# a value: on their own and conjoined with a predicate they are refused by name.
refuse capabilities "c++17 c++20" \
    "the predicate of refinement type 'Readable' states a memory capability, which is storage permission and not a property of a value" \
    "the predicate of refinement type 'Writable' states a memory capability, which is storage permission and not a property of a value" \
    "the predicate of refinement type 'ReadableNonNull' conjoins a memory capability with a predicate, which only a verified function's expects clause may do" <<'CPP'
type Readable = int* where (readable(self));
type Writable = int* where (writable(self));
type ReadableNonNull = int* where (self != nullptr && readable(self));

verified int read_one(Readable p)
    ensures (result == 0)
{
    return 0;
}

verified int write_one(Writable p)
    ensures (result == 0)
{
    return 0;
}

verified int read_two(ReadableNonNull p)
    ensures (result == 0)
{
    return 0;
}
CPP

# SPEC: RUNTIMECHECK-020, FORALL-001
# A validation runs its predicate as written, so a formal one is not validated
# at run time; and a quantifier binds a parameter declaration list, which is
# never empty (GRAMMAR.md 28).
refuse unusable "c++17 c++20" \
    "refinement type 'Four' states a formal predicate, which no validation can evaluate at run time" \
    "refinement type 'Everything': forall requires at least one binder" <<'CPP'
type Everything = unsigned where (forall () { self == 0u });

verified unsigned validated(unsigned raw)
    ensures (result == 4u)
{
    if (validate<Four>(raw)) {
        Four v = raw;
        return v;
    }
    return 4u;
}

verified Everything nothing() {
    return 0u;
}
CPP

# SPEC: REFINE-001, EDGECASE-039
# In C++14 an implication or a quantifier, which the projection states as a
# lambda, is not resolved, and every use of it fails closed. The note says
# why without naming the projection.
refuse cxx14 c++14 "the predicate of refinement type 'OutsideGap' was not resolved" \
    "note: Clang did not resolve this implication or quantifier, which C++L states for it as a closure; before C++17 a closure is not a literal type (C++ [basic.types])" \
    "the predicate of refinement type 'Below' was not resolved" \
    "the predicate of refinement type 'Even' was not resolved" <<'CPP'
verified OutsideGap thirty() {
    return 30;
}
CPP

echo 'formal refinement predicates that claim too much, rest on undefined operations, state capabilities or cannot be used are refused'
