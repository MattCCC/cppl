#!/usr/bin/env bash
# RFC 0032: CLI-001, CLI-002, CLI-003, CLI-004, CLI-006, CLI-007, CLI-008, CLI-010, CLI-019
#
# Objective-C++ units compiled by `cppl`: native Objective-C++
# compilation with checked C++ regions. Ordinary Objective-C++ is the code
# Clang makes of it. A verified C++ function in an Objective-C++ unit is
# checked as in a C++ unit and erased, and the unit is then the code Clang
# makes of the same program written by hand without its C++L. Objective-C
# names that are C++L words, and C++L words in strings and comments, are left
# as they are. An explicit language selects Objective-C++ for any file name,
# and the mathematical domains mean the same in both kinds of unit. The trust
# report of an Objective-C++ unit says that only its C++L is checked.
#
# Nothing here runs a program, so it needs no Objective-C runtime;
# e2e/objective_cpp_programs.sh runs them where one is installed.
set -euo pipefail

CPPL="$1"
FIXTURES="$2/objective_cpp"
WORK="$3"
CLANG="$4"
# shellcheck source=../support/equivalence.sh
source "$(dirname "$0")/../support/equivalence.sh"

mkdir -p "$WORK"
run=$(mktemp -d "$WORK/objective-cpp.XXXXXX")

# twin <what> <standard> <name> <source> <reference> [option...]
#
# Compiles <source> with `cppl` and its hand-erased <reference> with Clang, at
# -O0 and -O2, each copied to <name> in a directory of its own and compiled
# from there, and fails unless the two are the same code. The Objective-C
# runtime's module data names the file compiled, so both sides compile a file
# of the same name.
twin() {
    local what="$1" standard="$2" name="$3" source="$4" reference="$5"
    shift 5
    local left="$run/$what-$standard/cppl" right="$run/$what-$standard/native" level
    mkdir -p "$left" "$right"
    cp "$source" "$left/$name"
    cp "$reference" "$right/$name"
    for level in -O0 -O2; do
        (cd "$left" && assembly "code$level" "$CPPL" "-std=$standard" "$level" -I "$FIXTURES" "$@" "$name")
        (cd "$right" && assembly "code$level" "$CLANG" "-std=$standard" "$level" -I "$FIXTURES" "$@" "$name")
        same_code "$what in $standard at $level" "$left/code$level" "$right/code$level"
    done
}

# proven <report> <what> <count>
#
# Fails unless the trust report proves <count> of <what> and leaves nothing
# unresolved or trusted.
proven() {
    local report="$1" what="$2" count="$3"
    if ! grep -Eq "^$what proven: +$count$" "$report" || ! grep -Eq '^Unresolved obligations: +0$' "$report" ||
        ! grep -Eq '^Trusted solvers: +0$' "$report" || ! grep -Eq '^Trusted external axioms: +0$' "$report"; then
        echo "expected $count $what proven and nothing unresolved or trusted in $report:" >&2
        cat "$report" >&2
        exit 1
    fi
}

# Five sends in the program, two in its root class's ownership protocol.
messages() {
    local report=$1
    test "$(grep -c 'UNVERIFIED objective_c_message ' "$report")" = 7
    test "$(grep -Ec 'UNVERIFIED objective_c_message (Root::alloc|Calculator::calculate:|Root::dispose) ' "$report")" = 5
    grep -Fq 'UNVERIFIED objective_c_message Root::release ' "$report"
    grep -Fq 'UNVERIFIED objective_c_message Root::dealloc ' "$report"
}

for standard in c++17 c++20 c++23 c++26; do
    out="$run/$standard"
    mkdir -p "$out"

    # RFC 0032: CLI-002, CLI-004
    # Ordinary Objective-C++, with no C++L in it, is the code Clang makes of it.
    for level in -O0 -O2; do
        assembly "$out/ordinary-cppl$level" "$CPPL" "-std=$standard" "$level" "$FIXTURES/ordinary.mm"
        assembly "$out/ordinary-native$level" "$CLANG" "-std=$standard" "$level" "$FIXTURES/ordinary.mm"
        same_code "ordinary.mm in $standard at $level" "$out/ordinary-cppl$level" "$out/ordinary-native$level"
    done

    # RFC 0032: CLI-008, CLI-009, CLI-010
    # The verified function is checked as in a C++ unit, and the unit is then
    # the program written without its C++L, Objective-C classes, messages and
    # exceptions included.
    "$CPPL" "-std=$standard" -c "$FIXTURES/verified.mm" -o "$out/verified.o" --cppl-trust-report \
        "--cppl-emit-projection=$out/verified.runtime.mm" "--cppl-emit-trust-report=$out/verified.json" \
        > "$out/verified.report"
    proven "$out/verified.report" "Function contracts" 1
    # SPEC: FFI-001, FFI-002. The local C++ contract cannot certify the
    # receivers of messages in the program or its runtime.
    messages "$out/verified.report"
    grep -Fq '"objective_cpp": {' "$out/verified.json"
    grep -Fq '"objective_c": "UNVERIFIED"' "$out/verified.json"
    grep -Fq '"other_functions": "UNVERIFIED"' "$out/verified.json"
    test "$(grep -c '"kind": "objective_c_message"' "$out/verified.json")" = 7
    test "$(grep -Ec '"name": "(Root::alloc|Calculator::calculate:|Root::dispose)"' "$out/verified.json")" = 5
    if grep -Eq '\b(verified|expects|ensures)\b' <(grep -v '^# [0-9]' "$out/verified.runtime.mm"); then
        echo "C++L survived erasure in the runtime program of verified.mm" >&2
        exit 1
    fi
    grep -Fq 'return clamp(value, 100);' "$out/verified.runtime.mm"
    twin verified "$standard" unit.mm "$FIXTURES/verified.mm" "$FIXTURES/verified.reference.mm"
    twin exceptions "$standard" unit.mm "$FIXTURES/exceptions.mm" "$FIXTURES/exceptions.reference.mm"

    # RFC 0032: CLI-007
    # Selectors, methods, instance variables and a property named by C++L
    # words, and C++L words in strings and comments, are Objective-C++.
    "$CPPL" "-std=$standard" -c "$FIXTURES/vocabulary.mm" -o "$out/vocabulary.o" --cppl-trust-report \
        "--cppl-emit-projection=$out/vocabulary.runtime.mm" > "$out/vocabulary.report"
    proven "$out/vocabulary.report" "Function contracts" 1
    for written in '@selector(proof)' '@selector(verified)' '@selector(unsafe)' '@selector(law:proof:)' \
        '- (int)law:(int)value proof:(int)other' '- (int)ensures:(int)value expects:(int)other' \
        '@property(nonatomic) int verified;' '@synthesize verified = _verified;' '- (int)unsafe' \
        '"verified int f() ensures (result > 0) unsafe { } @Z"'; do
        if ! grep -Fq -e "$written" "$out/vocabulary.runtime.mm"; then
            echo "the runtime program of vocabulary.mm lost: $written" >&2
            exit 1
        fi
    done
    twin vocabulary "$standard" unit.mm "$FIXTURES/vocabulary.mm" "$FIXTURES/vocabulary.reference.mm"

    # RFC 0032: CLI-001, CLI-003
    # An explicit language makes a unit of any name Objective-C++, in each of
    # Clang's spellings, and `-ObjC++` does for a C++ name. The options Clang
    # reads only to preprocess, and the language options once each unit's
    # language is selected for it, are not reported unused, as Clang does not
    # report them compiling the source itself.
    cp "$FIXTURES/verified.mm" "$out/unit.source"
    cp "$FIXTURES/verified.mm" "$out/unit.cpp"
    spelling=0
    for selection in "-x objective-c++" "-xobjective-c++" "--language objective-c++" "--language=objective-c++"; do
        spelling=$((spelling + 1))
        # shellcheck disable=SC2086 # Each selection is the words it is written as.
        "$CPPL" "-std=$standard" -I "$FIXTURES" -c $selection "$out/unit.source" -o "$out/selected-$spelling.o" \
            --cppl-trust-report > "$out/selected-$spelling.report" 2> "$out/selected-$spelling.err"
        proven "$out/selected-$spelling.report" "Function contracts" 1
        if [ -s "$out/selected-$spelling.err" ]; then
            echo "compiling with $selection reported:" >&2
            cat "$out/selected-$spelling.err" >&2
            exit 1
        fi
    done
    "$CPPL" "-std=$standard" -I "$FIXTURES" -c -ObjC++ "$out/unit.cpp" -o "$out/objc.o" --cppl-trust-report \
        > "$out/objc.report" 2> "$out/objc.err"
    proven "$out/objc.report" "Function contracts" 1
    if [ -s "$out/objc.err" ]; then
        echo "compiling with -ObjC++ reported:" >&2
        cat "$out/objc.err" >&2
        exit 1
    fi
    twin selected "$standard" unit.source "$FIXTURES/verified.mm" "$FIXTURES/verified.reference.mm" -x objective-c++

    # SPEC: FFI-004, FFI-005, FFI-006, FFI-010. Clang treats even a
    # header as a source input under -ObjC++. Check the native code and
    # the scope of the judgments, including ordinary Objective-C messages.
    for suffix in c m h; do
        cp "$FIXTURES/verified.mm" "$out/unit.$suffix"
        "$CPPL" "-std=$standard" -I "$FIXTURES" -c "$out/unit.$suffix" -ObjC++ \
            -o "$out/override-$suffix.o" --cppl-trust-report > "$out/override-$suffix.report"
        proven "$out/override-$suffix.report" "Function contracts" 1
        grep -q '^Objective-C++ unit: ' "$out/override-$suffix.report"
        messages "$out/override-$suffix.report"
    done
    twin override "$standard" native.m "$FIXTURES/verified.mm" "$FIXTURES/verified.reference.mm" -ObjC++

    # RFC 0032: CLI-006, CLI-007
    # `@Z` is the mathematical integers in both kinds of unit, beside
    # Objective-C's own `@` words in one, and is erased from both.
    for unit in domain.mm domain.cpp; do
        "$CPPL" "-std=$standard" -c "$FIXTURES/$unit" -o "$out/$unit.o" --cppl-trust-report \
            "--cppl-emit-projection=$out/$unit.runtime" > "$out/$unit.report"
        proven "$out/$unit.report" "Laws" 2
        proven "$out/$unit.report" "Function contracts" 1
        if grep -Fq '@Z' <(grep -v '^# [0-9]' "$out/$unit.runtime"); then
            echo "a mathematical domain survived erasure in $unit" >&2
            exit 1
        fi
    done

    # RFC 0032: CLI-019
    # The report says what an Objective-C++ unit's claims are of: its C++L,
    # never the unit. A C++ unit's report is as it was.
    scope="only its verified functions, laws and proof declarations are checked; its Objective-C and its other"
    scope+=" functions are native code that no claim below covers"
    for report in "$out/verified.report" "$out/domain.mm.report"; do
        if [ "$(grep -c '^Objective-C++ unit: ' "$report")" != 1 ] || ! grep -Fq ".mm: $scope" "$report"; then
            echo "the report of an Objective-C++ unit does not say what it checked:" >&2
            cat "$report" >&2
            exit 1
        fi
    done
    if grep -q '^Objective-C++ unit: ' "$out/domain.cpp.report"; then
        echo "the report of a C++ unit names an Objective-C++ unit" >&2
        exit 1
    fi

    # SPEC: FFI-010. The machine-readable command names every input by
    # effective language, including ordinary code with no checked claims.
    (cd "$out" && "$CPPL" trust-report --cppl-json "-std=$standard" -I "$FIXTURES" \
        -x objective-c++ unit.cpp "$FIXTURES/ordinary.mm" > selected.json)
    sed -n '/^  "objective_cpp": {$/,/^  },$/p' "$out/selected.json" > "$out/scope"
    grep -Fq '"unit.cpp"' "$out/scope"
    grep -Fq '/ordinary.mm"' "$out/scope"
    grep -Fq '"objective_c": "UNVERIFIED"' "$out/scope"
    cp "$FIXTURES/domain.cpp" "$out/forced.mm"
    "$CPPL" trust-report --cppl-json "-std=$standard" -x c++ "$out/forced.mm" > "$out/cpp.json"
    if grep -q '"objective_cpp":' "$out/cpp.json"; then
        echo "the JSON report of a C++ unit names an Objective-C++ unit" >&2
        exit 1
    fi
    twin capital "$standard" capital.M "$FIXTURES/verified.mm" "$FIXTURES/verified.reference.mm"
done

# RFC 0032: CLI-001
# A unit compiled as Objective-C, by `-x objective-c` whatever its name or by
# `-ObjC` for a C++ name, holds Objective-C's `@` words and no C++L, and is the
# code Clang makes of it: none of its words is taken for C++L. No C++ standard
# applies to an Objective-C unit (Clang refuses `-std=c++17` with one), so it
# is compiled in the language's own default.
cp "$FIXTURES/objective_c.mm" "$run/objective_c.cpp"
for level in -O0 -O2; do
    assembly "$run/objective-c-cppl$level" "$CPPL" "$level" -x objective-c "$FIXTURES/objective_c.mm"
    assembly "$run/objective-c-native$level" "$CLANG" "$level" -x objective-c "$FIXTURES/objective_c.mm"
    same_code "objective_c.mm as Objective-C at $level" "$run/objective-c-cppl$level" "$run/objective-c-native$level"
    assembly "$run/objc-option-cppl$level" "$CPPL" "$level" -ObjC "$run/objective_c.cpp"
    assembly "$run/objc-option-native$level" "$CLANG" "$level" -ObjC "$run/objective_c.cpp"
    same_code "objective_c.cpp with -ObjC at $level" "$run/objc-option-cppl$level" "$run/objc-option-native$level"
done
echo 'Objective-C++ units compiled natively, with their C++ regions checked and erased'
