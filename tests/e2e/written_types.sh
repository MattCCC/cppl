#!/usr/bin/env bash
# SPEC: EXPR-024, EXPR-025, EXPR-031, COVERAGE-005, CONSTRUCT-064, ERASE-003
#
# Expressions that stand in a type, a qualifier or a template argument list
# (`fixtures/written_types.cpp`): a cast converts its operand and designates
# its object whatever its type is written with, `T()` is the zero of a scalar
# type wherever a value stands, a declaration has the initializer it writes
# and no other, and a qualified name is a member of the object before it or of
# the implicit one. Each contract is proven with nothing unresolved, the
# program prints what the contracts state, and the runtime program CPPL hands
# to Clang keeps every such type as it is written and behaves the same. The
# claims a reader would prove that took such an expression for an operand are
# refused by `negative/written_types.sh`.
set -euo pipefail
CPPL="$1"
FIXTURES="$2"
WORK="$3"
CLANG="$4"
mkdir -p "$WORK"
run=$(mktemp -d "$WORK/written-types.XXXXXX")

expected=$'2 3 5 7 8 10\n0 0 0 0 0 0\n3 2 3 0 0 8\n10 4 6 6 5 8\n11 5 8'

for standard in c++17 c++20 c++23 c++26; do
    "$CPPL" "-std=$standard" "$FIXTURES/written_types.cpp" -o "$run/program" \
        --cppl-trust-report "--cppl-emit-projection=$run/runtime.cpp" > "$run/report"
    for line in 'Laws proven: +1' 'Function contracts proven: +28' '  partial correctness only: +0' \
        'Unresolved obligations: +0' 'Trusted external axioms: +0' 'Unsafe regions: +0'; do
        if ! grep -Eq "^$line\$" "$run/report"; then
            echo "written_types ($standard) does not report '$line'" >&2
            cat "$run/report" >&2
            exit 1
        fi
    done

    output=$("$run/program")
    if [ "$output" != "$expected" ]; then
        printf 'written_types (%s) printed\n%s\nexpected\n%s\n' "$standard" "$output" "$expected" >&2
        exit 1
    fi

    # The runtime program is ordinary C++, with every type as it was written.
    for kept in '^ +return static_cast<decltype\(x\)>\(y\);$' '^ +return \(Pick<7, int>\)y;$' \
        '^ +static_cast<decltype\(x\)&&>\(y\)\.set\(n\);$' '^ +return decltype\(x\)\(\);$' \
        '^ +return decltype\(other\)::own;$' '^ +return other\.Derived::own;$'; do
        if ! grep -Eq "$kept" "$run/runtime.cpp"; then
            echo "the runtime program does not keep '$kept' ($standard)" >&2
            exit 1
        fi
    done
    if grep -Eq '__cppl_|expects|ensures|[^[:alnum:]_](law|old|verified) ' "$run/runtime.cpp"; then
        echo "formal text reached the runtime program ($standard)" >&2
        exit 1
    fi
    "$CLANG" "-std=$standard" -x c++-cpp-output "$run/runtime.cpp" -o "$run/erased"
    if [ "$("$run/erased")" != "$output" ]; then
        echo "the erased program behaves differently ($standard)" >&2
        exit 1
    fi
done
echo 'operands told apart from what stands in a type'
