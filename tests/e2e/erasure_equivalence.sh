#!/usr/bin/env bash
# SPEC: ERASE-002, ERASE-003, ERASE-004, ERASE-005, ERASE-006, ERASE-007, ERASE-010, ERASE-016
# SPEC: ERASEMATRIX-001, ERASEMATRIX-002, WORD-008, CORPUS-033, CORRECT-007
# TRUST.md TCB-ERASE-001, TCB-ERASE-002, TCB-ERASE-003, TCB-ERASE-004, TCB-ERASE-010
#
# Erased C++L behaves as, and is the same code as, the same program written in
# ordinary C++.
#
# Each C++L fixture in `fixtures/equivalence/` has a `.reference.cpp` twin: the
# same program erased by hand, as SPEC.md Annex M says each construct erases.
# The twin does not come from this implementation, so it can show erasure wrong
# where comparing the compiler's output with itself could not.
#
# In every supported standard, the C++L program and its twin must behave the
# same, printing the same output and exiting the same way, and must be the same
# code: identical assembly at -O0, where nothing is optimized away, and at -O2,
# where what is left is what runs. Identical code is what rules out a hidden
# check that happens to pass on the test input, a proof-only branch, a tag or a
# field, and a changed signature, on paths no input takes as well.
#
# Both are compiled under the same options. The compiler adds one of its own,
# `-fno-finite-loops`, where a contract is partial because of a loop (SPEC.md
# CORRECT-007), and the twin of such a program is compiled with it too.
#
# The runtime program the compiler hands Clang must also be the twin's text:
# token for token once both are preprocessed, whatever the spacing, comments
# and line markers. That rules out what no code is emitted for, such as a
# declaration nothing uses, and it is checked before anything is compiled.
set -euo pipefail

CPPL="$1"
FIXTURES="$2/equivalence"
WORK="$3"
CLANG="$4"
# The fixtures are compared in groups, each registered as a CTest test of its
# own (tests/CMakeLists.txt) so that the heavy ones run beside the rest rather
# than after them. A fixture belongs to the group in force where it is named.
SELECTED="${5:-core}"
case "$SELECTED" in
    core | providers | programs) ;;
    *)
        echo "unknown group of equivalence fixtures: $SELECTED" >&2
        exit 2
        ;;
esac
group=core
compared=0
# shellcheck source=../support/equivalence.sh
source "$(dirname "$0")/../support/equivalence.sh"
# shellcheck source=../support/parallel.sh
source "$(dirname "$0")/../support/parallel.sh"

mkdir -p "$WORK"
run=$(mktemp -d "$WORK/erasure-equivalence.XXXXXX")
cases_begin "$run/cases"

# The comparison is not vacuous. Programs that differ from an erased one only by
# a hidden runtime check, or only by a hidden field, are told apart from it at
# both levels.
for level in -O0 -O2; do
    for variant in erased checked tagged; do
        assembly "$run/tampered-$variant$level" "$CLANG" -std=c++17 "$level" "$FIXTURES/tampered/$variant.cpp"
    done
    for variant in checked tagged; do
        if cmp -s "$run/tampered-erased$level" "$run/tampered-$variant$level"; then
            echo "the comparison cannot see a $variant program at $level" >&2
            exit 1
        fi
    done
done
for variant in erased checked tagged declared; do
    tokens "$run/tampered-$variant.tokens" "$CLANG" c++17 "$FIXTURES/tampered/$variant.cpp"
done
for variant in checked tagged declared; do
    if cmp -s "$run/tampered-erased.tokens" "$run/tampered-$variant.tokens"; then
        echo "the text comparison cannot see a $variant program" >&2
        exit 1
    fi
done

# equivalent <fixture> <expected output> <trust-report line>...
#
# The report lines pin what the fixture exercises, so a construct that stopped
# being recognized, and so stopped being erased at all, cannot pass unnoticed.
# Each supported standard is compared, or those `standards` names for a fixture
# that needs a later one.
#
# Each standard is compared as a case of its own, in files of its own, so the
# comparisons run side by side (support/parallel.sh).
standards='c++17 c++20 c++23 c++26'
equivalent() {
    local fixture="$1" expected="$2"
    shift 2
    local standard
    [ "$group" = "$SELECTED" ] || return 0
    compared=$((compared + 1))
    for standard in $standards; do
        case_run equivalent_in "$fixture" "$standard" "$expected" "$@"
    done
}

# The fixtures with a loop that no `decreases` shows to end, which the compiler
# warns of and compiles without assuming that it does.
unending=' contextual_words contracts ghost_state path_splits refinements unsafe_boundaries '

# equivalent_in <fixture> <standard> <expected output> <trust-report line>...
equivalent_in() {
    local fixture="$1" standard="$2" expected="$3"
    shift 3
    local level line output loops='' listed=''
    local base="$run/$fixture-$standard"
    "$CPPL" "-std=$standard" "$FIXTURES/$fixture.cpp" -o "$base.cppl" --cppl-trust-report \
        "--cppl-emit-projection=$base.runtime.ii" > "$base.report" 2> "$base.err" || {
        cat "$base.err" >&2
        exit 1
    }
    ! grep -q "states no 'decreases'" "$base.err" || loops=-fno-finite-loops
    [[ "$unending" != *" $fixture "* ]] || listed=-fno-finite-loops
    if [ "$loops" != "$listed" ]; then
        echo "$fixture ($standard) is on the list of those with a loop not shown to end, or is warned of, and not both" >&2
        exit 1
    fi
    for line in 'Unresolved obligations: +0' "$@"; do
        if ! grep -Eq "^$line\$" "$base.report"; then
            echo "$fixture ($standard) does not report '$line'" >&2
            cat "$base.report" >&2
            exit 1
        fi
    done
    # Nothing generated for the analysis reaches the program.
    if grep -q '__cppl_' "$base.runtime.ii"; then
        echo "analysis scaffolding reached the runtime program of $fixture ($standard)" >&2
        exit 1
    fi
    # The runtime program is the twin's text.
    tokens "$base.runtime.tokens" "$CLANG" "$standard" "$base.runtime.ii"
    tokens "$base.reference.tokens" "$CLANG" "$standard" "$FIXTURES/$fixture.reference.cpp"
    same_text "$fixture ($standard)" "$base.runtime.tokens" "$base.reference.tokens"

    "$CLANG" "-std=$standard" ${loops:+"$loops"} "$FIXTURES/$fixture.reference.cpp" -o "$base.reference"
    output=$("$base.cppl")
    if [ "$output" != "$expected" ]; then
        printf '%s (%s) printed\n%s\nexpected\n%s\n' "$fixture" "$standard" "$output" "$expected" >&2
        exit 1
    fi
    if [ "$("$base.reference")" != "$output" ]; then
        echo "$fixture ($standard) and its reference behave differently" >&2
        exit 1
    fi

    for level in -O0 -O2; do
        assembly "$base$level.cppl" "$CPPL" "-std=$standard" "$level" "$FIXTURES/$fixture.cpp"
        assembly "$base$level.reference" "$CLANG" "-std=$standard" "$level" ${loops:+"$loops"} \
            "$FIXTURES/$fixture.reference.cpp"
        same_code "$fixture ($standard, $level)" "$base$level.cppl" "$base$level.reference"
    done
}

# SPEC: PROOFSRC-008
# Laws, a trusted law, proofs with refl, exact, apply, assume and rewrite, cases
# with omitted cases, decompose and contradiction erase to nothing, and `pure`
# leaves its function as written.
equivalent proofs '0 7 7 3 3 4' \
    'Laws proven: +7' 'Laws trusted: +1' 'Omitted cases proven: +2'

# Contracts, loop invariants and measures leave the functions and loops as
# written, the other specifiers stay, and each claim that a path cannot occur
# leaves an empty statement.
equivalent contracts '4 8 5 6 7 10 10 5 6 0 3 2 4 1 1' \
    'Function contracts proven: +15' 'Loop invariants proven: +8' 'Loop measures proven: +1' \
    'Impossible paths proven: +3'

# Refinements lower to their base type's alias: the same layout, the same type
# identity, the same construction.
equivalent refinements $'2 50 9 10 70 3 9\n16 4 4 8 12\n1 1 1 1\n2' \
    'Function contracts proven: +9' 'Loop invariants proven: +2'

# Every contextual word used as an ordinary name survives erasure of the same
# words used as C++L in the same unit.
equivalent contextual_words '136 36 55 78 17 5 7 6 7' \
    'Laws proven: +1' 'Function contracts proven: +3'

# SPEC: LAW-008, LAW-007, ERASE-005, ERASE-006, DECLCOVER-002
# A Law ordinary C++ would choose, were it a function, as the better overload,
# as a declaration hiding one, or as what satisfies a detection idiom, changes
# nothing: each template is verified at the arguments the program instantiates
# it at, while proofs still name each Law, from its namespace, from a nested
# one and from an unnamed one.
equivalent law_lookup '7 7 2' \
    'Laws proven: +5' '  by a written proof: +4' 'Function contracts proven: +3'

# SPEC: TERMINATION-004, LOOP-001, INTERACT-028
# Measures leave with the other clauses, on functions and on every loop form,
# and recursion and loops stay exactly as written: no counter, no check.
equivalent termination '0 9 0 6 0' \
    'Function contracts proven: +6' '  partial correctness only: +0' 'Recursive call measures proven: +5'

# SPEC: ERASE-011, GHOST-001
# A ghost declaration leaves whole, at the top of a body and inside a loop, one
# declaring two ghosts and one calling a pure function alike.
equivalent ghost_state '3 4' \
    'Function contracts proven: +2' 'Loop invariants proven: +4'

# SPEC: UNSAFE-001
# `unsafe` leaves a function declaration and a block alike: the function, the
# block's braces and every statement in it stay, and run as written.
equivalent unsafe_boundaries '42 3 9 4' \
    'Function contracts proven: +2' '  relying on unsafe code: +2' 'Unsafe regions: +5'

# SPEC: ABI-001, ERASE-010
# A class that declares members along with unnamed classes, unions and
# enumerations keeps the binary interface of every function that takes it.
equivalent unnamed_member_classes '3 4' 'Function contracts proven: +2'

# SPEC: CLASS-013, ABI-001
# A verified member function erases to the member function as written: const,
# mutating, static, overloaded, reference-qualified and declared in its class,
# with its class's members, layout and calling convention unchanged.
equivalent methods $'6 6 7 8 5 2 9\n6 0' \
    'Function contracts proven: +11' 'Call preconditions proven: +2' 'Loop invariants proven: +2'

# SPEC: CLASS-013, CLASS-016, ABI-001, ERASE-004
# A verified virtual function erases to the virtual function as written: each
# class keeps its virtual table and each override its slot, `override`, `final`
# and the pure-specifier stay, and a call through a base still dispatches.
equivalent virtual_functions $'3 4 4\n6 4 8' \
    'Function contracts proven: +7' 'Call preconditions proven: +1'

# SPEC: CONTRACT-011, CLASS-013, ABI-001, ERASE-004
# A verified constructor erases to the constructor as written: its signature,
# its mem-initializers as they are written and its body stay, and each class
# keeps its members, its default member initializers and its layout.
equivalent constructors '40 7 5' \
    'Function contracts proven: +7' 'Call preconditions proven: +2'

# SPEC: CLASS-013, ABI-002
# The places the verifier passes for an implicit object are no parameter of the
# program: each member function keeps the mangled name of its written signature
# -- `nested` and `declared_here` one `unsigned`, the `const` `get` none -- and
# the program defines exactly the symbols its erasure by hand defines. A member
# function defined in its class is inline, which ELF marks `.weak` and Mach-O
# marks `.globl`.
# The comparisons of `methods`, `virtual_functions` and `constructors` have to
# have ended before their files are read.
cases_end
for level in -O0; do
    [ "$SELECTED" = core ] || break
    base="$run/methods-c++20$level"
    for symbol in ZN5Meter13declared_hereEj ZN5Meter6nestedEj ZNK5Meter3getEv; do
        grep -Eq "^[[:space:]]*\\.(globl|weak)[[:space:]]+_+$symbol([[:space:]]|\$)" "$base.cppl" || {
            echo "a member function does not keep the mangled name of its written signature: $symbol ($level)" >&2
            exit 1
        }
    done
    defined='^[[:space:]]*\.(globl|weak)[[:space:]]'
    if [ "$(grep -E "$defined" "$base.cppl")" != "$(grep -E "$defined" "$base.reference")" ]; then
        echo "the methods program and its erasure by hand define different symbols ($level)" >&2
        exit 1
    fi
    # The virtual tables and the virtual functions of the classes of external
    # linkage are the program's own, under the names their erasure gives them.
    base="$run/virtual_functions-c++20$level"
    for symbol in ZTV5Meter ZTV5Exact ZNK5Meter7readingEj ZNK5Exact7readingEj; do
        grep -Eq "^[[:space:]]*\\.(globl|weak)[[:space:]]+_+$symbol([[:space:]]|\$)" "$base.cppl" || {
            echo "a virtual table or virtual function lost its symbol: $symbol ($level)" >&2
            exit 1
        }
    done
    if [ "$(grep -E "$defined" "$base.cppl")" != "$(grep -E "$defined" "$base.reference")" ]; then
        echo "the virtual_functions program and its erasure by hand define different symbols ($level)" >&2
        exit 1
    fi
    # Each constructor keeps the mangled name of its written signature: the
    # places of the object it constructs are no parameter of the program.
    base="$run/constructors-c++20$level"
    for symbol in ZN5GaugeC2Ej ZN4SpanC2Ejj ZN4SpanC2Ev ZN7CounterC2Ev; do
        grep -Eq "^[[:space:]]*\\.(globl|weak)[[:space:]]+_+$symbol([[:space:]]|\$)" "$base.cppl" || {
            echo "a constructor does not keep the mangled name of its written signature: $symbol ($level)" >&2
            exit 1
        }
    done
    if [ "$(grep -E "$defined" "$base.cppl")" != "$(grep -E "$defined" "$base.reference")" ]; then
        echo "the constructors program and its erasure by hand define different symbols ($level)" >&2
        exit 1
    fi
done

# SPEC: CASE-017, CASE-018, CASE-019, CASE-020, ERASE-016, TEMPLATE-001
# A case split or `decompose` in a verified body leaves an empty statement where
# it stood, a claim in an arm goes with its split, and an explicit instantiation
# of a verified template stays as the ordinary C++ it is.
equivalent path_splits $'1 1 1 1 0 5 1 3 1 1 1 1\n1' \
    'Function contracts proven: +15' 'Omitted cases proven: +27' 'Impossible paths proven: +1'

# SPEC: CONTRACTCOMP-002, EDGECASE-038, ERASE-001
# A default argument a verified call relies on is verified where the call
# stands (SPEC.md R.16), and stays in the program exactly as written, on a
# function, a member function and a template alike.
equivalent default_arguments $'take() == 50\nnarrow() == 7\ndoubled() == 8\nsum(10) == 13\nneed() == 70\nnested() == 7\nbumped(3) == 5\nwalk() == 0\nbelow(3) == 3\npicked() == 7\ncaller() == 148\nunsigned_caller() == 22\nmember_caller(6) == 10' \
    'Function contracts proven: +16' 'Call preconditions proven: +7' 'Recursive call measures proven: +1'

# SPEC: LOOP-001, LOOP-004, STMT-005, STDMODEL-019, ERASE-002
# A range-based for over a vector, a string, a span and arrays stays a
# range-based for, its clauses leaving no trace, and every one of them
# terminates by the measure of the positions left. `std::span` is C++20.
standards='c++20 c++23 c++26'
equivalent range_for $'sum_vector(v) == 17, sum_vector(empty) == 0\ncount_spaces(text) == 1\nsum_span(v) == 17, sum_span(empty) == 0\nsum_arrays() == 15\nlargest_digit() == 9\nreset_digits() == 2\nupcase_a("a banana") == A bAnAnA\nfirst_over(v, 5) == 12, first_over(v, 20) == 0\nsum_to_zero(v) == 13\npairs(v) == 323\nlargest_capped(values) == 7' \
    'Function contracts proven: +11' '  partial correctness only: +0' 'Loop invariants proven: +9' \
    'Loop measures proven: +20'
standards='c++17 c++20 c++23 c++26'

# SPEC: ERASE-001, ERASEMATRIX-002
# Proofs over every representation provider erase whole, however their arms
# nest, and no record they decompose changes layout.
group=providers
equivalent providers '8 12 8 16 24 8 1' 'Laws proven: +1' 'Proof declarations proven: +44'

# SPEC: ERASE-001, EXISTS-002, ADMISSIBLE-010
# Proofs of every logical form over ordinary programs -- conditional proofs,
# contradiction, disjunction, existentials, formal equality, instantiated and
# rewritten proofs, their composition, omitted cases and quantified
# propositions -- erase to the programs written by hand.
group=programs
equivalent conditional_proof '41' 'Laws proven: +8'
equivalent contradiction '1' 'Laws proven: +5'
equivalent disjunction '2 1' 'Laws proven: +9' 'Proof declarations proven: +1' 'Function contracts proven: +2' \
    'Call preconditions proven: +1'
equivalent existential '6 41' 'Laws proven: +5' 'Proof declarations proven: +2' 'Function contracts proven: +2' \
    'Call preconditions proven: +1' 'Assumption-free claims: +9'
equivalent formal_equality '2 7' 'Laws proven: +2' 'Proof declarations proven: +6' 'Function contracts proven: +1'
equivalent instantiated_proof '41' 'Laws proven: +7'
equivalent integer_domains '42 41' 'Laws proven: +2' 'Function contracts proven: +2' 'Defined operations proven: +2'
equivalent logical_composition '7 1' 'Laws proven: +5' 'Proof declarations proven: +8' \
    'Function contracts proven: +1'
equivalent omitted_case '0' 'Laws proven: +5' 'Omitted cases proven: +8'
equivalent quantified_propositions '40 1 3 2' 'Laws proven: +18' 'Proof declarations proven: +5' \
    'Function contracts proven: +4' 'Call preconditions proven: +1'
equivalent rewritten_proof '41' 'Laws proven: +5'
cases_end

if [ "$compared" -eq 0 ]; then
    echo "the group $SELECTED compares no fixture" >&2
    exit 1
fi

echo "erased C++L ($SELECTED) behaves as, and is the same code and text as, its ordinary C++ erasure"
