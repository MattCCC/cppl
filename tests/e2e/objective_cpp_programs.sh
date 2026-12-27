#!/usr/bin/env bash
# RFC 0032: CLI-002, CLI-004, CLI-008, CLI-010, CLI-013, CLI-025, CLI-026, CLI-029
#
# Objective-C++ programs compiled by `cppl` run as the programs Clang makes of
# the same sources. Ordinary Objective-C++, a verified C++ function called from
# Objective-C methods, Objective-C names that are C++L words, and Objective-C
# and C++ exceptions each behave as natively compiled; an Objective-C caller
# is owed no checked guarantee it did not establish; and a build of C++,
# Objective-C++ and Objective-C units, one of them named in no language of its
# own, links and runs with its dependencies recorded; and verified functions
# with C linkage are called from C and Objective-C as native ones are.
#
# The programs need an Objective-C runtime (support/objc_runtime.sh). Where
# none links a program that runs, exit 77. CTest treats that as a failure
# in ci-linux-interop and ci-macos-llvm and as a skip in portable configurations.
set -euo pipefail

CPPL="$1"
FIXTURES="$2/objective_cpp"
WORK="$3"
CLANG="$4"
# shellcheck source=../support/objc_runtime.sh
source "$(dirname "$0")/../support/objc_runtime.sh"

mkdir -p "$WORK"
run=$(mktemp -d "$WORK/objective-cpp-programs.XXXXXX")
if ! objc_runtime "$CLANG" "$FIXTURES" "$run"; then
    echo 'No Objective-C runtime available to run the programs' >&2
    exit 77
fi

# behaves <what> <expected> <cppl program> <native program>
#
# Runs both programs and fails unless each prints <expected> and exits 0.
behaves() {
    local what="$1" expected="$2" built="$3" native="$4" output
    for program in "$built" "$native"; do
        output=$("$program")
        if [ "$output" != "$expected" ]; then
            echo "$what: expected $program to print '$expected', got '$output'" >&2
            exit 1
        fi
    done
}

for standard in c++17 c++20 c++23 c++26; do
    out="$run/$standard"
    mkdir -p "$out"

    lifetime="$(dirname "$0")/../support/objc_lifetime.mm"
    "$CPPL" "-std=$standard" -I"$FIXTURES" "$lifetime" -o "$out/lifetime" "${OBJC_LIBRARIES[@]}"
    "$CLANG" "-std=$standard" -I"$FIXTURES" "$lifetime" -o "$out/lifetime-native" "${OBJC_LIBRARIES[@]}"
    behaves objc_lifetime.mm '1' "$out/lifetime" "$out/lifetime-native"

    # RFC 0032: CLI-002, CLI-004
    "$CPPL" "-std=$standard" "$FIXTURES/ordinary.mm" -o "$out/ordinary" "${OBJC_LIBRARIES[@]}"
    "$CLANG" "-std=$standard" "$FIXTURES/ordinary.mm" -o "$out/ordinary-native" "${OBJC_LIBRARIES[@]}"
    behaves ordinary.mm '38 area 24, perimeter 14 area 26, perimeter 20 1 11' "$out/ordinary" "$out/ordinary-native"

    # RFC 0032: CLI-008, CLI-010, CLI-013
    # Each call is from an Objective-C method, an unchecked caller; the
    # verified function's contract holds whatever it is passed.
    "$CPPL" "-std=$standard" "$FIXTURES/verified.mm" -o "$out/verified" "${OBJC_LIBRARIES[@]}" \
        --cppl-trust-report > "$out/verified.report"
    grep -Eq '^Function contracts proven: +1$' "$out/verified.report"
    "$CLANG" "-std=$standard" "$FIXTURES/verified.reference.mm" -o "$out/verified-native" "${OBJC_LIBRARIES[@]}"
    behaves verified.mm '0 50 100' "$out/verified" "$out/verified-native"

    # RFC 0032: CLI-013
    # SPEC: FFI-008
    # An Objective-C method calling a verified function with an argument its
    # precondition rules out is not checked code: no call precondition is
    # claimed for it, no runtime check is added, and the guarantee, conditional
    # on the precondition, is not owed there. The program prints what the body
    # computes, a result the postcondition rules out.
    "$CPPL" "-std=$standard" "$FIXTURES/unchecked_caller.mm" -o "$out/unchecked" "${OBJC_LIBRARIES[@]}" \
        --cppl-trust-report > "$out/unchecked.report"
    grep -Eq '^Function contracts proven: +1$' "$out/unchecked.report"
    grep -Eq '^Call preconditions proven: +0$' "$out/unchecked.report"
    output=$("$out/unchecked")
    if [ "$output" != '5 -1' ]; then
        echo "unchecked_caller.mm: expected '5 -1', got '$output'" >&2
        exit 1
    fi

    # RFC 0032: CLI-007
    "$CPPL" "-std=$standard" "$FIXTURES/vocabulary.mm" -o "$out/vocabulary" "${OBJC_LIBRARIES[@]}"
    "$CLANG" "-std=$standard" "$FIXTURES/vocabulary.reference.mm" -o "$out/vocabulary-native" \
        "${OBJC_LIBRARIES[@]}"
    behaves vocabulary.mm '3 5 7 7 21 51 1 verified int f() ensures (result > 0) unsafe { } @Z' \
        "$out/vocabulary" "$out/vocabulary-native"

    # RFC 0032: CLI-006
    "$CPPL" "-std=$standard" "$FIXTURES/domain.mm" -o "$out/domain" "${OBJC_LIBRARIES[@]}"
    "$CPPL" "-std=$standard" "$FIXTURES/domain.cpp" -o "$out/domain-cpp"
    behaves domain '42' "$out/domain" "$out/domain-cpp"

    # RFC 0032: CLI-004
    # Objective-C and C++ exceptions, with their cleanup, behave as natively
    # compiled. Whether one function catches both kinds is the runtime's: the
    # GNU runtime's Objective-C personality does not catch a C++ exception, so
    # there the native program ends as `cppl`'s must, with the same status and
    # output. Where the program completes, it prints what each catch made.
    "$CPPL" "-std=$standard" "$FIXTURES/exceptions.mm" -o "$out/exceptions" "${OBJC_LIBRARIES[@]}"
    "$CLANG" "-std=$standard" "$FIXTURES/exceptions.reference.mm" -o "$out/exceptions-native" \
        "${OBJC_LIBRARIES[@]}"
    built_status=0
    native_status=0
    built_output=$("$out/exceptions" 2> /dev/null) || built_status=$?
    native_output=$("$out/exceptions-native" 2> /dev/null) || native_status=$?
    if [ "$built_status" != "$native_status" ] || [ "$built_output" != "$native_output" ]; then
        echo "exceptions.mm: cppl's program exited $built_status printing '$built_output'," \
            "the native one $native_status printing '$native_output'" >&2
        exit 1
    fi
    # Each destructor adds 1000. The C++ catch adds 100 for each
    # character in "native", the Objective-C catch and finally add 1 and 10.
    expected="1011 $((1000 + 6 * 100)) 20"
    if [ "$native_status" = 0 ] && [ "$native_output" != "$expected" ]; then
        echo "exceptions.mm: expected '$expected', got '$native_output'" >&2
        exit 1
    fi

    # RFC 0032: CLI-001, CLI-003, CLI-025
    # A C++ unit, an Objective-C++ unit named in no language of its own and
    # selected by `-x`, and an Objective-C unit compiled natively, linked into
    # one program. Each verified unit's dependencies are recorded as Clang
    # records them.
    mixed="$out/mixed"
    mkdir -p "$mixed"
    cp "$FIXTURES/mixed/bridge.mm" "$mixed/bridge.source"
    "$CLANG" -c "$FIXTURES/mixed/plain.m" -o "$mixed/plain.o"
    "$CPPL" "-std=$standard" -I "$FIXTURES/mixed" -c "$FIXTURES/mixed/scale.cpp" -o "$mixed/scale.o" \
        -MD -MF "$mixed/scale.d" --cppl-trust-report > "$mixed/scale.report"
    grep -Eq '^Function contracts proven: +1$' "$mixed/scale.report"
    "$CPPL" "-std=$standard" -I "$FIXTURES/mixed" -c -x objective-c++ "$mixed/bridge.source" -o "$mixed/bridge.o" \
        -MD -MF "$mixed/bridge.d" --cppl-trust-report > "$mixed/bridge.report"
    grep -Eq '^Function contracts proven: +1$' "$mixed/bridge.report"
    for rule in scale bridge; do
        if ! grep -q 'shared\.h' "$mixed/$rule.d" || ! grep -q "^$mixed/$rule\.o:" "$mixed/$rule.d"; then
            echo "the dependencies of $rule are not recorded as Clang records them:" >&2
            cat "$mixed/$rule.d" >&2
            exit 1
        fi
    done
    "$CPPL" "-std=$standard" -I "$FIXTURES/mixed" "$FIXTURES/mixed/main.cpp" "$mixed/scale.o" "$mixed/bridge.o" \
        "$mixed/plain.o" -o "$mixed/program" "${OBJC_LIBRARIES[@]}"
    # The same build in one command: an explicit language selected for one
    # input and given back for the next, which Clang then names by itself.
    "$CPPL" "-std=$standard" -I "$FIXTURES/mixed" -x objective-c++ "$mixed/bridge.source" -x none \
        "$FIXTURES/mixed/scale.cpp" "$FIXTURES/mixed/main.cpp" "$mixed/plain.o" -o "$mixed/together" \
        "${OBJC_LIBRARIES[@]}"
    behaves 'the mixed build' '63 43' "$mixed/program" "$mixed/together"

    # RFC 0032: CLI-013, CLI-029
    # Verified C-linkage functions of an Objective-C++ unit called from C and
    # from Objective-C, and those of a C++ unit called from Objective-C, by
    # callers with no C++L, one passing an argument a precondition rules out:
    # each program runs as the one linked with the native objects does, and
    # finds the structure it passes laid out as the defining unit has it.
    # e2e/objective_cpp_c_linkage.sh compares the objects and the C++ unit
    # called from C.
    linkage="$out/linkage"
    mkdir -p "$linkage"
    source_dir="$FIXTURES/c_linkage"
    "$CPPL" "-std=$standard" -I "$FIXTURES" -I "$source_dir" -c "$source_dir/checked.mm" -o "$linkage/mm.o" \
        --cppl-trust-report > "$linkage/mm.report"
    # SPEC: FFI-008, FFI-010, FFI-011. The same export has a checked
    # definition and an unchecked entry point for Objective-C callers.
    grep -Fq 'contract of linkage_clamp (' "$linkage/mm.report"
    grep -Fq 'UNVERIFIED native_entry linkage_clamp ' "$linkage/mm.report"
    "$CLANG" "-std=$standard" -I "$FIXTURES" -I "$source_dir" -c "$source_dir/checked.reference.mm" \
        -o "$linkage/mm-native.o"
    "$CPPL" "-std=$standard" -I "$source_dir" -c "$source_dir/checked.cpp" -o "$linkage/cpp.o"
    "$CLANG" "-std=$standard" -I "$source_dir" -c "$source_dir/checked.reference.cpp" -o "$linkage/cpp-native.o"
    "$CLANG" -x c -std=c11 -I "$source_dir" -c "$source_dir/caller.c" -o "$linkage/caller-c.o"
    "$CLANG" -I "$source_dir" -c "$source_dir/caller.m" -o "$linkage/caller-m.o"
    for pairing in c-mm m-mm m-cpp; do
        caller="${pairing%-*}"
        unit="${pairing#*-}"
        "$CLANG" "$linkage/caller-$caller.o" "$linkage/$unit.o" -o "$linkage/$pairing" "${OBJC_LIBRARIES[@]}"
        "$CLANG" "$linkage/caller-$caller.o" "$linkage/$unit-native.o" -o "$linkage/$pairing-native" \
            "${OBJC_LIBRARIES[@]}"
        behaves "caller.$caller calling checked.$unit" '0 5 -1 42 42 layout same' "$linkage/$pairing" \
            "$linkage/$pairing-native"
    done

    # RFC 0032 CLI-029, CLI-032. Compile both sides from the same API.
    # The native callers see only its freshly generated C declaration.
    "$CPPL" "-std=$standard" "--cppl-emit-erased-header=$linkage/exported.h" "$source_dir/exported.h"
    "$CPPL" "-std=$standard" -c "$source_dir/exported.cpp" -o "$linkage/exported.o"
    for language in objective-c objective-c++; do
        mode=c11
        if [ "$language" = objective-c++ ]; then
            mode="$standard"
        fi
        "$CLANG" -x "$language" "-std=$mode" -Wall -Wextra -Werror -I "$linkage" \
            -c "$source_dir/exported_caller.m" -o "$linkage/$language.o"
        "$CLANG" "$linkage/$language.o" "$linkage/exported.o" "${OBJC_LIBRARIES[@]}" -o "$linkage/$language"
        "$linkage/$language"
    done
done
echo 'Objective-C++ programs compiled by cppl run as natively compiled'
