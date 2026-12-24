#!/usr/bin/env bash
# SPEC: FLOAT-001, FLOAT-002, FLOAT-003, FLOAT-004, CONSTRUCT-002, COVERAGE-012, EDGECASE-025, EDGECASE-026
# TRUST.md TCB-ARITH-007, TCB-ARITH-008, TCB-ARITH-009, TCB-ARITH-010
# `float` and `double` as IEC 559 binary32 and binary64, compiled with
# `-ffp-contract=off`: rounding, precision, signed zero, division, every
# update, truncation at the bounds of `int` and `unsigned`, narrowing and
# widening, subnormals, comparisons and the paths they decide, a NaN taking
# the path on which none holds, members and elements, a call inside a
# conversion, orders proven from rows of the kernel's float lemma table, and
# operations on unknowns that literal bounds make defined, bounded by those
# rows. Every contract and every defined operation is proven with
# nothing unresolved and nothing trusted in each language mode, each claim is
# reported resting on the default floating-point environment, in its own
# contract or body or through a call, and the program and its erasure print
# what was proven. A unit that mentions no floating value and imports a
# contract that does is reported resting on the environment through it. The
# refused counterparts are driven by `negative/floating_values.sh`.
set -euo pipefail
CPPL="$1"
FIXTURES="$2"
WORK="$3"
CLANG="$4"
mkdir -p "$WORK"
run=$(mktemp -d "$WORK/floating-values.XXXXXX")
expected='0 1 16777216.0 1 0 1.50 2.25
-2 0 2147483647 -2147483648 0.100000001 0.50
1 1 0 1 1 0 1
1 1 1
-1 0 0 1.50 2.50 0.25 2.50 -2147483648
0.75 0.25 -0.25 -0.50 0.50 -0.50 -0.75 -99 0
1'
environment='assumes the default floating-point environment (rounding to nearest, ties to even; subnormals neither flushed nor read as zero; no exception trapped)'
for standard in c++17 c++20 c++23 c++26; do
    "$CPPL" "-std=$standard" -ffp-contract=off "$FIXTURES/floating_values.cpp" -o "$run/program" \
        --cppl-trust-report "--cppl-emit-projection=$run/runtime.cpp" \
        "--cppl-emit-trust-report=$run/report.json" > "$run/report"
    grep -Eq '^Function contracts proven: +40$' "$run/report"
    grep -Eq '^Call preconditions proven: +2$' "$run/report"
    grep -Eq '^Defined operations proven: +38$' "$run/report"
    grep -Eq '^Unresolved obligations: +0$' "$run/report"
    grep -Eq '^Trusted solvers: +0$' "$run/report"
    grep -Eq '^Trusted external axioms: +0$' "$run/report"
    # The default environment is an assumption beside each claim, never a
    # fact. The two proof-only Laws and the integer contract of `identity` are
    # assumption-free, and every other claim says where it rests on it.
    grep -Eq '^Assumption-free claims: +3$' "$run/report"
    grep -Eq '^Library-model-dependent claims: +0$' "$run/report"
    grep -Eq '^Floating-point-environment-dependent claims: +39$' "$run/report"
    [ "$(grep -cF -- "$environment, in its own contract or body" "$run/report")" = 38 ]
    grep -A1 -F 'contract of ordered_integers' "$run/report" |
        { grep -qF -- "$environment, through a verified call it makes" && cat > /dev/null; }
    if grep -F 'contract of identity' "$run/report" | { grep -q 'environment' && cat > /dev/null; }; then
        echo "the integer contract of 'identity' is reported resting on the environment in $standard" >&2
        exit 1
    fi
    grep -Eq '^    "floating_environment_dependent_claims": 39,$' "$run/report.json"
    [ "$(grep -c '^      "floating_environment": {$' "$run/report.json")" = 39 ]
    [ "$(grep -c '^      "floating_environment": null,$' "$run/report.json")" = 3 ]
    [ "$(grep -c '^        "through": "own_contract_or_body"$' "$run/report.json")" = 38 ]
    [ "$(grep -c '^        "through": "verified_call"$' "$run/report.json")" = 1 ]
    grep -q '^        "assumption": "default floating-point environment",$' "$run/report.json"
    test "$("$run/program")" = "$expected"
    # The operations are the program's own.
    grep -Fq 'return 0.1 + 0.2 == 0.3;' "$run/runtime.cpp"
    grep -Fq 'x += 1.0f;' "$run/runtime.cpp"
    grep -Fq 'return static_cast<int>(2147483647.5);' "$run/runtime.cpp"
    "$CLANG" "-std=$standard" -ffp-contract=off -x c++-cpp-output "$run/runtime.cpp" -o "$run/erased"
    test "$("$run/erased")" = "$expected"
done

# Options that restore IEEE 754 semantics, or bear only on what the model
# assumes and reports, leave the fixture verified: `-ffp-model=strict` turns
# contraction off by name.
"$CPPL" -std=c++20 -ffp-model=strict -fhonor-nans -fno-math-errno -ffp-exception-behavior=strict \
    "$FIXTURES/floating_values.cpp" -o "$run/strict" --cppl-trust-report > "$run/strict.report"
grep -Eq '^Function contracts proven: +40$' "$run/strict.report"
grep -Eq '^Unresolved obligations: +0$' "$run/strict.report"
test "$("$run/strict")" = "$expected"

# The options of a configuration file count as those of the command line do,
# and come before them: it may turn contraction off itself, and what it turns
# on the command line turns off again.
mkdir "$run/config"
for held in '# how this program is compiled\n\n  -Wall -DUNUSED=1\n-ffp-contract=off\n:' '-ffp-contract=fast\n:-ffp-contract=off'; do
    # shellcheck disable=SC2059 # the text holds the line ends
    printf -- "${held%:*}" > "$run/config/clang++.cfg"
    # shellcheck disable=SC2086 # an option or none
    "$CPPL" -std=c++20 "--config-user-dir=$run/config" ${held##*:} "$FIXTURES/floating_values.cpp" \
        -o "$run/configured" --cppl-trust-report > "$run/configured.report"
    grep -Eq '^Function contracts proven: +40$' "$run/configured.report"
    test "$("$run/configured")" = "$expected"
done

# --- Through an interface ----------------------------------------------------
# A contract proven over floating values, recorded in a verification interface,
# carries the environment as a model; a unit that imports it and states no
# floating value itself, compiled with Clang's defaults, rests on it through
# the imported contract, and on no library model.
mkdir -p "$run/interface"
printf '#pragma once\n\nverified bool ordered(int m, int n)\n    expects (m <= n)\n    ensures (result);\n' \
    > "$run/interface/ordered.hpp"
printf '#include "ordered.hpp"\n\nbool ordered(int m, int n) {\n    return static_cast<double>(m) <= static_cast<double>(n);\n}\n' \
    > "$run/interface/ordered.cpp"
printf '#include "ordered.hpp"\n\nverified bool next(int a)\n    expects (a < 100)\n    ensures (result)\n{\n    return ordered(a, a + 1);\n}\n\nint main() {\n    return next(3) ? 0 : 1;\n}\n' \
    > "$run/interface/client.cpp"
(
    cd "$run/interface"
    "$CPPL" -std=c++20 -ffp-contract=off -c ordered.cpp -o ordered.o --cppl-emit-interface=ordered.cppli \
        --cppl-trust-report > ordered.report
    grep -q ' default%20floating-point%20environment$' ordered.cppli
    "$CPPL" -std=c++20 -c client.cpp -o client.o --cppl-import-interface=ordered.cppli --cppl-trust-report \
        --cppl-emit-trust-report=client.json > client.report
    grep -Eq '^Floating-point-environment-dependent claims: +1$' client.report
    grep -A1 -F 'contract of next' client.report | { grep -qF -- "$environment, through an imported contract" && cat > /dev/null; }
    grep -Eq '^Library-model-dependent claims: +0$' client.report
    grep -Eq '^Assumption-free claims: +0$' client.report
    grep -q '^        "through": "imported_contract"$' client.json
    "$CLANG" ordered.o client.o -o program
    ./program
)
echo 'binary32 and binary64 values proven as IEC 559 rounds them, resting on the default floating-point environment, in every language mode'
