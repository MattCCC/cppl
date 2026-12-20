#!/usr/bin/env bash
# `throw` on verified paths (SPEC.md 33, EXCEPT-001, Annex K.1). A path that
# throws owes no postcondition, every path that returns still owes it, the
# thrown value's evaluation owes its own obligations, and the program keeps
# its C++ exception behavior. A contract whose body has no path that returns
# holds vacuously, and the trust report says so of it and of no other.
set -euo pipefail

CPPL="$1"
FIXTURES="$2"
WORK="$3"
CLANG="$4"

mkdir -p "$WORK"
run=$(mktemp -d "$WORK/exceptions.XXXXXX")

for standard in c++17 c++20 c++23 c++26; do
    binary="$run/exceptions_$standard"
    report="$run/exceptions_$standard.report"
    "$CPPL" "-std=$standard" "$FIXTURES/exceptions.cpp" -o "$binary" --cppl-trust-report \
        "--cppl-emit-projection=$run/runtime_$standard.cpp" "--cppl-emit-trust-report=$run/$standard.json" > "$report"

    # SPEC: EXCEPT-001, EXCEPTCONCUR-001
    grep -Eq "^Function contracts proven: +6$" "$report"
    grep -Eq "^Unresolved obligations: +0$" "$report"
    grep -Eq "^Trusted external axioms: +0$" "$report"
    grep -Eq "^Trusted solvers: +0$" "$report"

    # SPEC: CLASS-002, CONTRACT-002
    # The contract of a body none of whose paths returns normally holds
    # vacuously, and the report says so of it and of no other contract.
    vacuous=$(sed -n '/^Contracts holding vacuously:/,/^Partial-correctness contracts:/p' "$report" |
        sed -E 's/ \([^()]*\), identity [0-9a-f]{16}$//')
    expected_vacuous='Contracts holding vacuously: 1
  contract of never_returns
    ensures holds vacuously: no path of its body returns normally
Partial-correctness contracts: 0'
    if [ "$vacuous" != "$expected_vacuous" ]; then
        echo "the report does not list exactly never_returns as holding vacuously:" >&2
        echo "$vacuous" >&2
        exit 1
    fi
    grep -Eq '^    "vacuous_contracts": 1,$' "$run/$standard.json"
    [ "$(grep -c '^      "vacuous": true,$' "$run/$standard.json")" = 1 ]
    [ "$(grep -c '^      "vacuous": false,$' "$run/$standard.json")" = 5 ]

    # SPEC: EXCEPT-002, ERASE-003
    # The throws are the program's own, unchanged.
    for written in 'throw std::invalid_argument("negative");' 'throw Error::too_large;' 'throw x + 1;' \
        'throw std::runtime_error("eight of nine");'; do
        if ! grep -Fq -e "$written" "$run/runtime_$standard.cpp"; then
            echo "the runtime program lost: $written" >&2
            exit 1
        fi
    done

    output=$("$binary")
    if [ "$output" != "4 40 10" ]; then
        echo "expected the verified program to print '4 40 10', got '$output'" >&2
        exit 1
    fi

    # SPEC: CONSTRUCT-103, EXCEPTCONCUR-001, EXCEPTCONCUR-005, ERASE-005.
    # Execute both the driver output and the ordinary C++ projection.
    projection="$run/expressions_$standard.cpp"
    "$CPPL" "-std=$standard" "$FIXTURES/throw_expressions.cpp" -o "$run/expressions_$standard" \
        --cppl-trust-report "--cppl-emit-projection=$projection" > "$run/expressions_$standard.report"
    grep -Eq '^Function contracts proven: +20$' "$run/expressions_$standard.report"
    grep -Eq '^Unresolved obligations: +0$' "$run/expressions_$standard.report"
    grep -Fq 'x >= 0 ? x : throw x' "$projection"
    grep -Fq 'noexcept(!can_fail)' "$projection"
    "$run/expressions_$standard"
    "$CLANG" "-std=$standard" -x c++-cpp-output "$projection" -o "$run/projected_$standard"
    "$run/projected_$standard"
done

# SPEC: CLASS-002, VERIFIED-023
# A report never claims more than is proven. A path that returns is owed the
# postcondition, and its function is not said to hold vacuously, even where
# what the path supposes cannot hold: nothing proves it cannot be reached. A
# `contradiction` on that path proves it, and then no path returns.
cat > "$run/unreached.cpp" <<'PROGRAM'
pure unsigned zero() {
    return 0u;
}

proof nothing()
    proves (zero() == 0u)
{
    refl;
}

verified unsigned returns_unreached(unsigned x)
    expects (x > 3u)
    ensures (result == 5u)
{
    if (x > 2u)
        throw x;
    return 0u;
}

verified unsigned contradicts_return(unsigned x)
    expects (x > 3u)
    ensures (result == 5u)
{
    if (x > 2u)
        throw x;
    contradiction nothing;
    return 0u;
}

int main() {
    return 0;
}
PROGRAM
"$CPPL" -std=c++20 -fsyntax-only "$run/unreached.cpp" --cppl-trust-report > "$run/unreached.report"
grep -Eq '^Function contracts proven: +2$' "$run/unreached.report"
grep -Eq '^Impossible paths proven: +1$' "$run/unreached.report"
unreached=$(sed -n '/^Contracts holding vacuously:/,/^Partial-correctness contracts:/p' "$run/unreached.report" |
    sed -n 's/^  contract of \([a-z_]*\) .*$/\1/p')
if [ "$(grep -c '^Contracts holding vacuously: 1$' "$run/unreached.report")" != 1 ] ||
    [ "$unreached" != contradicts_return ]; then
    cat "$run/unreached.report" >&2
    echo "a contract is said to hold vacuously where no proof shows that no path returns" >&2
    exit 1
fi

echo "throwing paths owe no postcondition, returning paths do, and the program keeps its exceptions"
