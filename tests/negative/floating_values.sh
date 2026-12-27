#!/usr/bin/env bash
# SPEC: FLOAT-001, FLOAT-002, FLOAT-003, FLOAT-004, CONSTRUCT-002, EDGECASE-025, EDGECASE-026, EDGECASE-027
# TRUST.md TCB-ARITH-007, TCB-ARITH-009, TCB-ARITH-010
# What floating values cannot let through. An operation C++ leaves undefined
# owes its condition and is left unproven, at its position, where nothing
# shows it: a divisor that may be +0 or -0, an overflow, a NaN from no NaN
# operand, a truncation `int` or `unsigned` cannot hold, a narrowing overflow,
# a negation whose operand is unknown, and the precondition of a call inside a
# conversion, and operations on unknowns whose literal bounds still admit an
# undefined evaluation, one step past the bounds the accepted fixture proves
# defined. A claim true of real numbers or of
# values that are never a NaN is refused. A construct not lowered is refused
# by name. A target whose floating semantics are not established for the
# options, configuration files and pragmas the unit is compiled with refuses
# every floating type, naming the option, file, macro or pragma. The accepted counterpart is
# `fixtures/floating_values.cpp`, driven by `e2e/floating_values.sh`.
set -euo pipefail

CPPL="$1"
FIXTURES="$2"
NEGATIVE="$FIXTURES/negative"
WORK="$3"

mkdir -p "$WORK"
run=$(mktemp -d "$WORK/floating-values.XXXXXX")

# refuse <name> <source> <standard> <options> <diagnostic>...: the unit is
# refused, no program is produced, nothing is described as proven, and each
# diagnostic is reported.
refuse() {
    local name="$1" source="$2" standard="$3" options="$4"
    shift 4
    local status=0
    # shellcheck disable=SC2086 # the options are words
    "$CPPL" "-std=$standard" $options --cppl-trust-report "$source" -o "$run/$name" > "$run/$name.log" 2>&1 ||
        status=$?
    if [ "$status" -eq 0 ]; then
        echo "$name was accepted in $standard with '$options'" >&2
        cat "$run/$name.log" >&2
        exit 1
    fi
    if [ -e "$run/$name" ]; then
        echo "a program was produced for $name" >&2
        exit 1
    fi
    if grep -qE "PROVEN|C\+\+L Trust Report" "$run/$name.log"; then
        echo "$name was described as proven" >&2
        cat "$run/$name.log" >&2
        exit 1
    fi
    local diagnostic
    for diagnostic in "$@"; do
        if ! grep -qF -- "$diagnostic" "$run/$name.log"; then
            echo "$name did not fail for the stated reason in $standard with '$options': $diagnostic" >&2
            cat "$run/$name.log" >&2
            exit 1
        fi
    done
}

undefined='is not shown to have defined behavior'
for standard in c++17 c++20 c++23 c++26; do
    refuse floating_obligations "$NEGATIVE/floating_obligations.cpp" "$standard" -ffp-contract=off \
        "floating_obligations.cpp:14:12: error [kernel-rejection]: an operation in verified function 'ratio' $undefined: floating division by zero: the divisor 'y' of '(x / y)' ('double') is not shown to be other than +0 and -0" \
        "floating_obligations.cpp:14:12: error [kernel-rejection]: an operation in verified function 'ratio' $undefined: floating overflow or invalid operation: '(x / y)' ('double')" \
        "floating_obligations.cpp:20:12: error [kernel-rejection]: an operation in verified function 'negative_zero' $undefined: floating division by zero: the divisor '-0.0' of '(1.0 / -0.0)'" \
        "floating_obligations.cpp:26:12: error [kernel-rejection]: an operation in verified function 'overflow' $undefined: floating overflow or invalid operation: '(1e+308 * 10.0)'" \
        "floating_obligations.cpp:32:12: error [kernel-rejection]: an operation in verified function 'difference' $undefined: floating overflow or invalid operation: '(x - y)'" \
        "floating_obligations.cpp:38:29: error [kernel-rejection]: an operation in verified function 'out_of_range' $undefined: unrepresentable floating conversion: '2147483648.0' of type 'double' is not shown to be finite with a truncation that is a value of 'int'" \
        "floating_obligations.cpp:44:34: error [kernel-rejection]: an operation in verified function 'below_zero' $undefined: unrepresentable floating conversion: '-1.0' of type 'double' is not shown to be finite with a truncation that is a value of 'unsigned int'" \
        "floating_obligations.cpp:51:34: error [kernel-rejection]: an operation in verified function 'bounded' $undefined: unrepresentable floating conversion: 'x' of type 'double' is not shown to be finite with a truncation that is a value of 'unsigned int'" \
        "floating_obligations.cpp:57:31: error [kernel-rejection]: an operation in verified function 'narrowing' $undefined: floating overflow or invalid operation: '(float)1e+39' ('float')" \
        "floating_obligations.cpp:63:12: error [kernel-rejection]: an operation in verified function 'doubled' $undefined: floating overflow or invalid operation: '(x + x)' ('double')" \
        "floating_obligations.cpp:76:32: error [proof-failure]: call-site precondition for 'converted_call -> identity' is not proven" \
        "floating_obligations.cpp:82:12: error [kernel-rejection]: an operation in verified function 'quotient_of_zeros' $undefined: floating division by zero: the divisor '0.0' of '(0.0 / 0.0)' ('double')" \
        "floating_obligations.cpp:82:12: error [kernel-rejection]: an operation in verified function 'quotient_of_zeros' $undefined: floating overflow or invalid operation: '(0.0 / 0.0)' ('double')"
    [ "$(grep -c "$undefined" "$run/floating_obligations.log")" = 13 ] || {
        echo "floating_obligations.cpp left another number of operations unproven" >&2
        cat "$run/floating_obligations.log" >&2
        exit 1
    }

    # Bounds that still admit an undefined evaluation, each one step past a
    # proven counterpart in the accepted fixture, and a claim they falsify.
    refuse floating_bounded "$NEGATIVE/floating_bounded.cpp" "$standard" -ffp-contract=off \
        "floating_bounded.cpp:19:12: error [kernel-rejection]: an operation in verified function 'positive_divisor' $undefined: floating overflow or invalid operation: '(x / y)' ('double')" \
        "floating_bounded.cpp:26:12: error [kernel-rejection]: an operation in verified function 'overflowing_sum' $undefined: floating overflow or invalid operation: '(x + y)' ('double')" \
        "floating_bounded.cpp:33:12: error [kernel-rejection]: an operation in verified function 'straddling_divisor' $undefined: floating division by zero: the divisor 'y' of '(x / y)' ('double')" \
        "floating_bounded.cpp:33:12: error [kernel-rejection]: an operation in verified function 'straddling_divisor' $undefined: floating overflow or invalid operation: '(x / y)' ('double')" \
        "floating_bounded.cpp:40:12: error [kernel-rejection]: an operation in verified function 'unbounded_factor' $undefined: floating overflow or invalid operation: '(x * y)' ('double')" \
        "floating_bounded.cpp:47:29: error [kernel-rejection]: an operation in verified function 'edge_truncated' $undefined: unrepresentable floating conversion: 'x' of type 'float' is not shown to be finite with a truncation that is a value of 'int'" \
        "floating_bounded.cpp:54:12: error [kernel-rejection]: return path 'bounded_past path 1' does not satisfy its contract"
    # The divisor bounded below by +0 is shown nonzero; only its quotient's
    # range is left.
    [ "$(grep -c "$undefined" "$run/floating_bounded.log")" = 6 ] || {
        echo "floating_bounded.cpp left another number of operations unproven" >&2
        cat "$run/floating_bounded.log" >&2
        exit 1
    }

    refuse floating_claims "$NEGATIVE/floating_claims.cpp" "$standard" -ffp-contract=off \
        "floating_claims.cpp:14:12: error [kernel-rejection]: return path 'tenths path 1' does not satisfy its contract" \
        "floating_claims.cpp:20:12: error [proof-failure]: verified function 'same' does not satisfy its contract" \
        "floating_claims.cpp:26:12: error [proof-failure]: verified function 'complement' does not satisfy its contract" \
        "floating_claims.cpp:33:12: error [proof-failure]: verified function 'crossed' does not satisfy its contract" \
        "floating_claims.cpp:40:12: error [proof-failure]: verified function 'strict' does not satisfy its contract" \
        "floating_claims.cpp:46:29: error [kernel-rejection]: return path 'rounded path 1' does not satisfy its contract" \
        "floating_claims.cpp:53:12: error [proof-failure]: verified function 'separated' does not satisfy its contract" \
        "floating_claims.cpp:59:12: error [proof-failure]: verified function 'signed_zero' does not satisfy its contract" \
        "floating_claims.cpp:67:12: error [kernel-rejection]: return path 'precise path 1' does not satisfy its contract" \
        "floating_claims.cpp:78:12: error [kernel-rejection]: return path 'kept path 1' does not satisfy its contract"

    refuse floating_constructs "$NEGATIVE/floating_constructs.cpp" "$standard" -ffp-contract=off \
        "floating_constructs.cpp:15:22: error [unsupported-semantics]: 'extended' returns 'long double', which is not modeled" \
        "only 'float' and 'double' are modeled floating types, as IEC 559 binary32 and binary64 (SPEC.md FLOAT-004)" \
        "floating_constructs.cpp:21:17: error [unsupported-semantics]: verified function 'root' has a body this implementation cannot state as a value: it calls a function that is not declared pure, so its value is not a mathematical function of its arguments: 'sqrt'" \
        "floating_constructs.cpp:27:17: error [unsupported-semantics]: verified function 'fused' has a body this implementation cannot state as a value: it calls a function that is not declared pure, so its value is not a mathematical function of its arguments: 'fma'" \
        "floating_constructs.cpp:33:14: error [unsupported-semantics]: verified function 'rounding' has a body this implementation cannot state as a value: it calls a function that is not declared pure, so its value is not a mathematical function of its arguments: 'fegetround'" \
        "floating_constructs.cpp:39:17: error [unsupported-semantics]: verified function 'huge' has a body this implementation cannot state as a value: the value of this floating literal is not in the range of 'double', which makes the program ill-formed ([lex.fcon])"
done

# --- The target --------------------------------------------------------------
# Every floating type is refused, naming what was not established, where the
# accepted fixture is compiled without contraction turned off, or with an
# option, a macro or a pragma that relaxes IEEE 754.
accepted="$FIXTURES/floating_values.cpp"
returns="floating_values.cpp:55:17: error [unsupported-semantics]: 'halved' returns 'double', which is not modeled"
contraction="floating-point contraction is not turned off, so 'a * b + c' may be evaluated with one rounding; compile with -ffp-contract=off (SPEC.md FLOAT-004)"
refuse default_contraction "$accepted" c++20 "" "$returns" "$contraction"
refuse contraction_after "$accepted" c++20 "-ffp-contract=off -ffp-contract=fast" "$returns" "$contraction"
refuse contraction_reset "$accepted" c++20 "-ffp-contract=off -fno-fast-math" "$returns" "$contraction"
refuse fast_math "$accepted" c++20 "-ffast-math -ffp-contract=off" "$returns" \
    "the program is compiled with fast-math, which relaxes IEEE 754 (SPEC.md FLOAT-004)"
refuse ofast "$accepted" c++20 "-ffp-contract=off -Ofast" "$returns" \
    "the program is compiled with fast-math, which relaxes IEEE 754 (SPEC.md FLOAT-004)"
refuse aggressive "$accepted" c++20 "-ffp-contract=off -ffp-model=aggressive" "$returns" \
    "the program is compiled with fast-math, which relaxes IEEE 754 (SPEC.md FLOAT-004)"
refuse finite_math "$accepted" c++20 "-ffp-contract=off -ffinite-math-only" "$returns" \
    "the target does not define __FINITE_MATH_ONLY__ as 0, which IEC 559 binary32 and binary64 have (SPEC.md FLOAT-004)"
# These are x86 target tests, not host tests. Use a header-free unit and
# compile only: neither an x86 sysroot nor an x86 linker is needed on ARM.
printf 'verified double halved()\n    ensures (result == 1.5)\n{\n    return 3.0 / 2.0;\n}\n' > "$run/x87.cpp"
x87_return="x87.cpp:1:17: error [unsupported-semantics]: 'halved' returns 'double', which is not modeled"
x87_reason="the target evaluates 'float' or 'double' outside SSE registers, where the x87 unit holds excess precision (SPEC.md FLOAT-004)"
refuse no_sse2 "$run/x87.cpp" c++20 "--target=x86_64-unknown-linux-gnu -ffp-contract=off -mno-sse2 -c" \
    "$x87_return" "$x87_reason"
refuse x87 "$run/x87.cpp" c++20 "--target=i386-unknown-linux-gnu -ffp-contract=off -march=i386 -c" \
    "$x87_return" "$x87_reason"
# The driver reads the options of a configuration file before those of the
# command line: one that bears on evaluation refuses there as here, and
# contraction that the command line turns on again is on.
mkdir "$run/config"
configured="-ffp-contract=off --config-user-dir=$run/config"
# Clang can reassociate the subtraction even with contraction disabled.
# At 2^53 the addition rounds back to its first operand.
printf '%s\n' '[[gnu::noinline]] verified double difference(double a, double b)' \
    '    expects (a == 9007199254740992.0 && b == 1.0)' \
    '    ensures (result == 0.0) { return (a + b) - a; }' \
    'int main() { return difference(9007199254740992.0, 1.0) != 0.0; }' > "$run/reassociate.cpp"
"$CPPL" -std=c++20 -O2 -ffp-contract=off --cppl-trust-report "$run/reassociate.cpp" \
    -o "$run/strict" > "$run/strict.log"
grep -Eq '^Function contracts proven: +1$' "$run/strict.log"
"$run/strict"
for option in -cl-unsafe-math-optimizations -cl-fast-relaxed-math -cl-mad-enable -cl-no-signed-zeros; do
    reason="the program is compiled with '$option', which bears on floating-point evaluation"
    if [[ $option == -cl-fast-relaxed-math ]]; then
        reason="the program is compiled with fast-math, which relaxes IEEE 754 (SPEC.md FLOAT-004)"
    fi
    refuse "opencl$option" "$run/reassociate.cpp" c++20 "-O2 -ffp-contract=off $option" "$reason"
    printf '%s\n' "$option" > "$run/config/clang++.cfg"
    refuse "configured$option" "$run/reassociate.cpp" c++20 "-O2 $configured" "$reason"
done
printf -- '# relaxed\n-Wall -fno-signed-zeros\n' > "$run/config/clang++.cfg"
refuse configured "$accepted" c++20 "$configured" "$returns" \
    "the program is compiled with '-fno-signed-zeros', which bears on floating-point evaluation in a way this compiler does not model (SPEC.md FLOAT-004)"
printf -- '-ffp-contract=off\n' > "$run/config/clang++.cfg"
refuse configured_first "$accepted" c++20 "-ffp-contract=on --config-user-dir=$run/config" "$returns" \
    "floating-point contraction is not turned off"
# What a file holds beyond options written as plain words is Clang's to read:
# an option it moves behind the command line, a file it includes, quotes and a
# continued line refuse.
printf -- '-fno-signed-zeros\n' > "$run/config/more.cfg"
for held in '$-ffp-contract=fast' '@more.cfg' '"-fno-signed-zeros"' '-fno-signed-\
zeros' '-DROOT=<CFGDIR>'; do
    printf '%s\n' "$held" > "$run/config/clang++.cfg"
    refuse configured_otherwise "$accepted" c++20 "$configured" "$returns" \
        "clang++.cfg', which holds more than plain options, so how floating-point code is evaluated is not read from it (SPEC.md FLOAT-004)"
done
for option in -ffp-model=fast -fno-honor-nans -fno-honor-infinities -funsafe-math-optimizations -fno-signed-zeros \
    -freciprocal-math -fassociative-math -fapprox-func -fexcess-precision=fast -fdenormal-fp-math=preserve-sign \
    -fcx-limited-range -mdaz-ftz -mllvm; do
    arguments="-ffp-contract=off $option"
    [ "$option" = -mllvm ] && arguments="-ffp-contract=off -mllvm -inline-threshold=1"
    refuse "option${option//[^a-z]/_}" "$accepted" c++20 "$arguments" "$returns" \
        "the program is compiled with '$option', which bears on floating-point evaluation in a way this compiler does not model (SPEC.md FLOAT-004)"
done

# A pragma that bears on floating-point evaluation, anywhere in the unit: in
# the source, from a macro or from a header it includes.
for pragma in 'STDC FENV_ACCESS ON' 'STDC FP_CONTRACT ON' 'STDC CX_LIMITED_RANGE ON' 'clang fp contract(fast)' \
    'clang fp reassociate(on)' 'float_control(precise, off)' 'fenv_access(on)' 'GCC optimize("fast-math")'; do
    printf '#pragma %s\n' "$pragma" | cat - "$accepted" > "$run/pragma.cpp"
    refuse pragma "$run/pragma.cpp" c++20 -ffp-contract=off \
        "pragma.cpp:56:17: error [unsupported-semantics]: 'halved' returns 'double', which is not modeled" \
        "the unit has '#pragma $pragma', which bears on how floating-point code is evaluated (SPEC.md FLOAT-004)"
done
printf '#define CONTRACTED _Pragma("clang fp contract(fast)")\nCONTRACTED\n' | cat - "$accepted" > "$run/macro.cpp"
refuse macro "$run/macro.cpp" c++20 -ffp-contract=off \
    "the unit has '#pragma clang fp contract(fast)', which bears on how floating-point code is evaluated (SPEC.md FLOAT-004)"
printf '#pragma STDC FENV_ACCESS ON\n' > "$run/environment.hpp"
printf '#include "environment.hpp"\n' | cat - "$accepted" > "$run/included.cpp"
refuse included "$run/included.cpp" c++20 -ffp-contract=off \
    "the unit has '#pragma STDC FENV_ACCESS ON', which bears on how floating-point code is evaluated (SPEC.md FLOAT-004)"
echo 'floating operations left unproven, claims refused, constructs refused by name and targets refused by what they do not establish'
