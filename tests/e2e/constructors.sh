#!/usr/bin/env bash
# SPEC: CONTRACT-011, CLASS-004, REFINEOBL-007, COVERAGE-055, DEFINEDBEHAVIOR-010
# SPEC: CONSTRUCT-062, CONSTRUCT-140
#
# User-provided constructors (`fixtures/constructors.cpp`): each is verified
# against its contract, its members initialized in the order C++ runs, and each
# construction a verified body makes owes the constructor's precondition and
# supposes its postcondition. In every supported standard each contract is
# proven with nothing unresolved, the program runs as written, and the runtime
# program CPPL hands to Clang is the source with the contracts blanked: every
# constructor keeps its mem-initializers and its body, and the program compiles
# as ordinary C++ on its own. The refused halves are in
# `negative/constructors.sh`.
set -euo pipefail
CPPL="$1"
FIXTURES="$2"
WORK="$3"
CLANG="$4"
mkdir -p "$WORK"
run=$(mktemp -d "$WORK/constructors.XXXXXX")

expected=$'40 63\n7 4\n11 42\n12\n7 19\n10'

for standard in c++17 c++20 c++23 c++26; do
    # SPEC: STORAGE-007, STORAGE-008, CONTRACT-011
    "$CPPL" "-std=$standard" "$FIXTURES/constructor_transfer.cpp" -o "$run/transfer" \
        --cppl-trust-report "--cppl-emit-projection=$run/transfer.ii" > "$run/transfer.report"
    grep -Eq '^Function contracts proven: +5$' "$run/transfer.report"
    grep -Eq '^Assumption-free claims: +5$' "$run/transfer.report"
    grep -Eq '^Unresolved obligations: +0$' "$run/transfer.report"
    grep -Fq 'const Ticket to(static_cast<Ticket&&>(from));' "$run/transfer.ii"
    grep -Fq 'const Ticket to = from;' "$run/transfer.ii"
    "$run/transfer"
    "$CLANG" "-std=$standard" -x c++-cpp-output "$run/transfer.ii" -o "$run/transfer-erased"
    "$run/transfer-erased"
    "$CPPL" "-std=$standard" "$FIXTURES/constructor_measure.cpp" -o "$run/measure" \
        --cppl-trust-report "--cppl-emit-projection=$run/measure.ii" > "$run/measure.report"
    grep -Eq '^Function contracts proven: +5$' "$run/measure.report"
    grep -Eq '^Unresolved obligations: +0$' "$run/measure.report"
    grep -Eq '^Trust-dependent claims: +0$' "$run/measure.report"
    "$run/measure"
    "$CLANG" "-std=$standard" -x c++-cpp-output "$run/measure.ii" -o "$run/measure-erased"
    "$run/measure-erased"
    "$CPPL" "-std=$standard" "$FIXTURES/constructor_subobjects.cpp" -o "$run/parts" \
        --cppl-trust-report "--cppl-emit-projection=$run/parts.cpp" > "$run/parts.report"
    grep -Eq '^Unresolved obligations: +0$' "$run/parts.report"
    grep -q 'contract of Gate::Gate (' "$run/parts.report"
    "$run/parts"
    "$CLANG" "-std=$standard" -x c++-cpp-output "$run/parts.cpp" -o "$run/parts-erased"
    "$run/parts-erased"

    # SPEC: CLASS-004, CLASS-005, CLASS-020, EXCEPT-001
    # An exception leaving a constructor destroys what it constructed, each
    # destructor proven where it runs, and reaches the caller's handler.
    "$CPPL" "-std=$standard" "$FIXTURES/constructor_exceptions.cpp" -o "$run/exceptions" \
        --cppl-trust-report "--cppl-emit-projection=$run/exceptions.cpp" > "$run/exceptions.report"
    for line in 'Function contracts proven: +13' 'Unresolved obligations: +0' 'Trusted external axioms: +0'; do
        if ! grep -Eq "^$line\$" "$run/exceptions.report"; then
            echo "constructor_exceptions ($standard) does not report '$line'" >&2
            cat "$run/exceptions.report" >&2
            exit 1
        fi
    done
    [ "$("$run/exceptions")" = $'4 0 2 11\n9 1\n14' ]
    "$CLANG" "-std=$standard" -x c++-cpp-output "$run/exceptions.cpp" -o "$run/exceptions-erased"
    [ "$("$run/exceptions-erased")" = $'4 0 2 11\n9 1\n14' ]

    # SPEC: CLASS-004, CLASS-015, CLASS-019
    # Parameters of class type and by reference to const, and members that take
    # a whole value.
    "$CPPL" "-std=$standard" "$FIXTURES/constructor_parameters.cpp" -o "$run/parameters" \
        --cppl-trust-report "--cppl-emit-projection=$run/parameters.cpp" > "$run/parameters.report"
    for line in 'Function contracts proven: +17' 'Unresolved obligations: +0' 'Trusted external axioms: +0'; do
        if ! grep -Eq "^$line\$" "$run/parameters.report"; then
            echo "constructor_parameters ($standard) does not report '$line'" >&2
            cat "$run/parameters.report" >&2
            exit 1
        fi
    done
    [ "$("$run/parameters")" = $'13 8 9\n1 3 12 8' ]
    "$CLANG" "-std=$standard" -x c++-cpp-output "$run/parameters.cpp" -o "$run/parameters-erased"
    [ "$("$run/parameters-erased")" = $'13 8 9\n1 3 12 8' ]

    "$CPPL" "-std=$standard" "$FIXTURES/constructors.cpp" -o "$run/program" \
        --cppl-trust-report "--cppl-emit-projection=$run/runtime.cpp" > "$run/report"
    for line in 'Function contracts proven: +23' '  partial correctness only: +0' 'Call preconditions proven: +9' \
        'Unresolved obligations: +0' 'Trusted external axioms: +0' 'Unsafe regions: +0'; do
        if ! grep -Eq "^$line\$" "$run/report"; then
            echo "constructors ($standard) does not report '$line'" >&2
            cat "$run/report" >&2
            exit 1
        fi
    done
    # Each constructor is a claim of its own, named by its class.
    for claim in Gauge::Gauge Span::Span Counter::Counter Window::Window Reading::Reading Segment::Segment \
        Gauge::scaled gauge_level gauge_scaled span_width counted window_sum reading_scaled segment_length Scale::Scale Ruler::Ruler defaulted; do
        grep -q "contract of $claim (" "$run/report"
    done

    output=$("$run/program")
    if [ "$output" != "$expected" ]; then
        printf 'constructors (%s) printed\n%s\nexpected\n%s\n' "$standard" "$output" "$expected" >&2
        exit 1
    fi

    # The runtime program is ordinary C++: no probe reaches it, and each
    # constructor keeps its mem-initializers, written where they were.
    if grep -q '__cppl_' "$run/runtime.cpp"; then
        echo "analysis scaffolding reached the runtime program ($standard)" >&2
        exit 1
    fi
    for kept in '^ +: level\(value\)$' '^ +: low\(base\), high\(low \+ width\)$' \
        '^ +: count\{\}$' '^ +: open\(false\)$' '^ +explicit Gauge\(unsigned value\)$' \
        '^ +: from\{start\}, to\{start \+ length, from\.x\}, marks\{length\}, closed\{\}$' \
        '^Reading::Reading\(unsigned raw\) : value\(raw\), scale\(2u\) \{\}$'; do
        if ! grep -Eq "$kept" "$run/runtime.cpp"; then
            echo "the runtime program does not keep '$kept' ($standard)" >&2
            exit 1
        fi
    done
    if grep -Eq 'expects|ensures' "$run/runtime.cpp"; then
        echo "a contract clause reached the runtime program ($standard)" >&2
        exit 1
    fi
    "$CLANG" "-std=$standard" -x c++-cpp-output "$run/runtime.cpp" -o "$run/erased"
    if [ "$("$run/erased")" != "$output" ]; then
        echo "the erased program behaves differently ($standard)" >&2
        exit 1
    fi
done
