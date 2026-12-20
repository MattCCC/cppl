#!/usr/bin/env bash
# RFC 0032: CLI-001, CLI-006, CLI-009
#
# What Objective-C++ units cannot let through. A false postcondition in an
# Objective-C++ unit is refused by the same rules, with the same diagnostics,
# as in a C++ unit. C++L in a unit compiled as C or Objective-C, whatever its
# name, is refused, and so is a native Objective-C unit's, by the native
# compiler. Objective-C's `@` words in a C++ unit are refused as before. The
# accepted twins are in `fixtures/objective_cpp/`, driven by
# `e2e/objective_cpp.sh`.
set -euo pipefail

CPPL="$1"
FIXTURES="$2/negative"
WORK="$3"

mkdir -p "$WORK"
run=$(mktemp -d "$WORK/objective-cpp.XXXXXX")

# refuse <name> <source> <diagnostic>... -- [option...]
#
# Compiles <source> to an object and fails unless it is refused, nothing is
# written, nothing is described as proven, and each diagnostic is reported.
refuse() {
    local name="$1" source="$2"
    shift 2
    local diagnostics=()
    while [ "$#" -gt 0 ] && [ "$1" != -- ]; do
        diagnostics+=("$1")
        shift
    done
    if [ "$#" -gt 0 ]; then
        shift
    fi
    local status=0
    "$CPPL" "$@" --cppl-trust-report -c "$source" -o "$run/$name.o" > "$run/$name.log" 2>&1 || status=$?

    if [ "$status" -eq 0 ]; then
        echo "$name was accepted" >&2
        cat "$run/$name.log" >&2
        exit 1
    fi
    if [ -e "$run/$name.o" ]; then
        echo "an object was produced for $name" >&2
        exit 1
    fi
    if grep -qE "PROVEN|C\+\+L Trust Report" "$run/$name.log"; then
        echo "$name was described as proven" >&2
        cat "$run/$name.log" >&2
        exit 1
    fi
    local diagnostic
    for diagnostic in "${diagnostics[@]}"; do
        if ! grep -qF -- "$diagnostic" "$run/$name.log"; then
            echo "$name did not fail for the stated reason: $diagnostic" >&2
            cat "$run/$name.log" >&2
            exit 1
        fi
    done
}

for standard in c++17 c++20 c++23 c++26; do
    # SPEC: FFI-013. Even a function covered as C++ cannot certify a
    # translation unit compiled in Objective-C++ mode under either profile.
    for profile in memory-safe memory-safe-strict; do
        refuse "$profile-$standard" "$2/memory_safety/covered_value.cpp" \
            "function 'covered_value' is not covered: its runtime operations are not modeled" \
            -- "-std=$standard" "--cppl-profile=$profile" -x objective-c++
        refuse "$profile-native-$standard" "$2/objective_cpp/verified.mm" \
            "declaration 'ObjCImplementationDecl' is not covered" \
            -- "-std=$standard" "--cppl-profile=$profile"
    done

    # RFC 0032: CLI-009
    # The same function in a C++ unit and an Objective-C++ unit: refused by
    # the same rules, with the same diagnostics, the unit's name aside.
    cp "$FIXTURES/objective_cpp_false_postcondition.cpp" "$run/false_postcondition.cpp"
    cp "$FIXTURES/objective_cpp_false_postcondition.cpp" "$run/false_postcondition.mm"
    for unit in false_postcondition.cpp false_postcondition.mm; do
        refuse "$unit-$standard" "$run/$unit" \
            "$unit:8:5: error [proof-failure]: verified function 'clamp' does not satisfy its contract" \
            "$unit:8:5: note: counterexample: the goal is false when value = 0, maximum = 0" -- "-std=$standard"
        sed "s/$unit/UNIT/g" "$run/$unit-$standard.log" > "$run/$unit-$standard.diagnostics"
    done
    if ! cmp -s "$run/false_postcondition.cpp-$standard.diagnostics" \
        "$run/false_postcondition.mm-$standard.diagnostics"; then
        echo "a C++ unit and an Objective-C++ unit are refused differently in $standard:" >&2
        diff "$run/false_postcondition.cpp-$standard.diagnostics" \
            "$run/false_postcondition.mm-$standard.diagnostics" >&2 || true
        exit 1
    fi
    # SPEC: FFI-004, FFI-013. A native suffix under -ObjC++ must
    # reach the same proof obligation, even when the flag follows -c.
    for suffix in c m h; do
        cp "$FIXTURES/objective_cpp_false_postcondition.cpp" "$run/refused.$suffix"
        refuse "override-$suffix-$standard" "$run/refused.$suffix" \
            "refused.$suffix:8:5: error [proof-failure]: verified function 'clamp' does not satisfy its contract" \
            "refused.$suffix:8:5: note: counterexample: the goal is false when value = 0, maximum = 0" \
            -- "-std=$standard" -ObjC++
    done
    # Among Objective-C declarations, too.
    refuse "among-objective-c-$standard" "$FIXTURES/objective_cpp_false_postcondition.mm" \
        "objective_cpp_false_postcondition.mm:16:5: error [proof-failure]: verified function 'clamp' does not satisfy its contract" \
        "objective_cpp_false_postcondition.mm:16:5: note: counterexample: the goal is false when value = 0, maximum = 0" \
        -- "-std=$standard"

    # RFC 0032: CLI-006
    refuse "words-in-cpp-$standard" "$FIXTURES/objective_cpp_words_in_cpp.cpp" \
        "objective_cpp_words_in_cpp.cpp:6:10: error [cppl-syntax]: '@end' is not a C++L mathematical domain" \
        "objective_cpp_words_in_cpp.cpp:9:16: error [cppl-syntax]: '@interface' is not a C++L mathematical domain" \
        -- "-std=$standard"
done

# RFC 0032: CLI-001
# C++L in a unit compiled as C or Objective-C. The unit is checked when
# compiled as C++ or Objective-C++, so it is refused below for its language
# alone. No C++ standard applies to a C or Objective-C unit (Clang refuses
# `-std=c++17` with either), so those are compiled in each language's own
# default standard.
other="$2/objective_cpp/language_neutral.cpp"
for standard in c++17 c++20 c++23 c++26; do
    for selection in c++ objective-c++; do
        "$CPPL" "-std=$standard" -c -x "$selection" "$other" -o "$run/neutral.o" --cppl-trust-report \
            > "$run/neutral-$selection-$standard.report"
        grep -Eq '^Function contracts proven: +1$' "$run/neutral-$selection-$standard.report"
    done
done
cp "$other" "$run/other_language.mm"
refuse c-selected "$other" \
    "error [unsupported-semantics]: '$other' contains C++L constructs and is compiled as 'c', selected by '-x c', a language C++L does not verify" \
    "note: C++L verifies C++ and Objective-C++ units; select one of them for it, or remove its C++L constructs" \
    -- -x c
refuse objc-option "$other" \
    "error [unsupported-semantics]: '$other' contains C++L constructs and is compiled as 'objective-c', selected by '-ObjC', a language C++L does not verify" \
    -- -ObjC
# `-ObjC` wins over `-ObjC++`, as in Clang.
refuse objc-options "$other" \
    "error [unsupported-semantics]: '$other' contains C++L constructs and is compiled as 'objective-c', selected by '-ObjC', a language C++L does not verify" \
    -- -ObjC++ -ObjC
refuse objective-c-selected "$run/other_language.mm" \
    "error [unsupported-semantics]: '$run/other_language.mm' contains C++L constructs and is compiled as 'objective-c', selected by '-x objective-c', a language C++L does not verify" \
    -- -x objective-c
refuse c-header-selected "$run/other_language.mm" \
    "error [unsupported-semantics]: '$run/other_language.mm' contains C++L constructs and is compiled as 'c-header', selected by '-x c-header', a language C++L does not verify" \
    -- -x c-header
# Objective-C's own `@` words, which are never C++L in a unit compiled as
# Objective-C, do not hide the C++L beside them.
cat "$2/objective_cpp/objective_c.mm" "$other" > "$run/objective_c_and_cppl.mm"
refuse objective-c-words-and-cppl "$run/objective_c_and_cppl.mm" \
    "error [unsupported-semantics]: '$run/objective_c_and_cppl.mm' contains C++L constructs and is compiled as 'objective-c', selected by '-x objective-c', a language C++L does not verify" \
    -- -x objective-c
# A native Objective-C unit is the native compiler's: C++L does not read it,
# and Clang refuses its C++L.
cp "$other" "$run/native.m"
refuse native-objective-c "$run/native.m" "native.m:7:1: error: unknown type name 'verified'"
echo 'C++L outside a verified language refused; Objective-C++ refused as C++'
