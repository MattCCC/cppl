#!/usr/bin/env bash
# SPEC: CONTRACT-011, CLASS-004, REFINEOBL-007, COVERAGE-055, DEFINEDBEHAVIOR-010
# SPEC: CONSTRUCT-062, CONSTRUCT-140
#
# User-provided constructors (`fixtures/constructors.cpp`): each is verified
# against its contract, its members initialized in the order C++ runs, and each
# construction a verified body makes owes the constructor's precondition and
# supposes its postcondition. In every supported standard each contract is
# proven with nothing unresolved, the program runs as written, and the runtime
# program C++L hands to Clang is the source with the contracts blanked: every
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

for standard in c++17 c++20 c++23; do
    "$CPPL" "-std=$standard" "$FIXTURES/constructor_subobjects.cpp" -o "$run/parts" \
        --cppl-trust-report "--cppl-emit-projection=$run/parts.cpp" > "$run/parts.report"
    grep -Eq '^Unresolved obligations: +0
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
    for kept in '^ +: level\(value\) \{$' '^ +: low\(base\),$' '^ +high\(low \+ width\) \{\}$' \
        '^ +: count\{\} \{\}$' '^ +: open\(false\) \{$' '^ +explicit Gauge\(unsigned value\)$' \
        '^ +to\{start \+ length, from\.x\},$' \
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
 "$run/parts.report"
    grep -q 'contract of Gate::Gate (' "$run/parts.report"
    "$run/parts"
    "$CLANG" "-std=$standard" -x c++-cpp-output "$run/parts.cpp" -o "$run/parts-erased"
    "$run/parts-erased"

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
    for kept in '^ +: level\(value\) \{$' '^ +: low\(base\),$' '^ +high\(low \+ width\) \{\}$' \
        '^ +: count\{\} \{\}$' '^ +: open\(false\) \{$' '^ +explicit Gauge\(unsigned value\)$' \
        '^ +to\{start \+ length, from\.x\},$' \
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
