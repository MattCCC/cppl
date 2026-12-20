#!/usr/bin/env bash
# SPEC: DEP-002, DEP-006, DEP-007, ERASE-003
# Parameters and results whose refinement reads an earlier parameter
# (`fixtures/dependent_signatures.cpp`): laws, proofs, several parameters in a
# chain, callers, a declaration and its definition, templates, a parameter
# hiding a constant, qualified families and converted indices. Every claim is
# proven with nothing unresolved and nothing trusted in each language mode, and
# the erased program is ordinary C++ with no trace of the memberships. The
# refused counterparts are driven by `negative/dependent_signatures.sh`.
set -euo pipefail
CPPL="$1"
FIXTURES="$2"
WORK="$3"
CLANG="$4"
mkdir -p "$WORK"
run=$(mktemp -d "$WORK/dependent-signatures.XXXXXX")

expected=$'2 5 7 4\n11 5 3\n8 254'

# SPEC: DEP-006, DEP-007, TUBOUND-004, ABI-004. The object file contains
# ordinary Item values. Its interface binds both occurrences of the index.
cat > "$run/api.hpp" <<'CPP'
struct Item { unsigned value; };
type Within(unsigned n) = Item where (self.value < n);
verified auto carry(const unsigned n, const Within<n> item) -> Within<n>
    ensures (result.value == item.value);
CPP
cat > "$run/library.cpp" <<'CPP'
#include "api.hpp"
Item carry(const unsigned, const Item item) { return item; }
CPP
cat > "$run/client.cpp" <<'CPP'
#include "api.hpp"
verified unsigned call() ensures (result == 3u) {
    Item i{3u};
    Item out = carry(4u, i);
    return out.value;
}
int main() { return call() == 3u ? 0 : 1; }
CPP
sed 's/Within<n> item/Within<n + 1u> item/' "$run/api.hpp" > "$run/changed.hpp"
sed 's/api.hpp/changed.hpp/' "$run/client.cpp" > "$run/mismatch.cpp"

for standard in c++17 c++20 c++23 c++26; do
    "$CPPL" "-std=$standard" "$FIXTURES/dependent_signatures.cpp" -o "$run/program" \
        --cppl-trust-report "--cppl-emit-projection=$run/runtime.cpp" > "$run/report"
    for line in 'Laws proven: +7' 'Function contracts proven: +15' 'Call preconditions proven: +9' \
        'Unresolved obligations: +0' 'Trusted solvers: +0' 'Trusted external axioms: +0'; do
        if ! grep -Eq "^$line\$" "$run/report"; then
            echo "dependent signatures ($standard) do not report '$line'" >&2
            cat "$run/report" >&2
            exit 1
        fi
    done
    test "$("$run/program")" = "$expected"

    if grep -Eq '__cppl_|\b(ensures|expects|proves)\b' "$run/runtime.cpp"; then
        echo "analysis scaffolding or a clause reached the runtime program ($standard)" >&2
        exit 1
    fi
    "$CLANG" "-std=$standard" -x c++-cpp-output -pedantic-errors -Werror "$run/runtime.cpp" -o "$run/erased"
    test "$("$run/erased")" = "$expected"

    # SPEC: DEP-003, DEP-005, DEP-006, DEP-007, REFINE-015, REFINE-017
    # SPEC: REFINE-004, REFINE-027, REFINE-028, REFINE-038. Membership
    # is established in the proof. Only ordinary parameters reach the native call.
    "$CPPL" "-std=$standard" "$FIXTURES/conditional_indices.cpp" -o "$run/conditional" \
        --cppl-trust-report "--cppl-emit-projection=$run/conditional.cpp" > "$run/report"
    grep -Eq '^Laws proven: +8$' "$run/report"
    grep -Eq '^Function contracts proven: +12$' "$run/report"
    grep -Eq '^Call preconditions proven: +1$' "$run/report"
    grep -Eq '^Trust-dependent claims: +0$' "$run/report"
    grep -Eq '^Unresolved obligations: +0$' "$run/report"
    if grep -Eq '__cppl_|\b(law|proves|verified|expects|ensures|where|witness|over_two)\b|capped\(n\)>' "$run/conditional.cpp"; then
        exit 1
    fi
    grep -Fq 'return x & ~1u;' "$run/conditional.cpp"
    "$run/conditional"
    "$CLANG" "-std=$standard" -x c++-cpp-output -pedantic-errors -Werror "$run/conditional.cpp" -o "$run/scalar"
    "$run/scalar"

    "$CPPL" "-std=$standard" "$FIXTURES/dependent_records.cpp" -o "$run/records" \
        --cppl-trust-report "--cppl-emit-projection=$run/records.ii" > "$run/report"
    grep -Eq '^Laws proven: +6$' "$run/report"
    grep -Eq '^Function contracts proven: +4$' "$run/report"
    grep -Eq '^Call preconditions proven: +3$' "$run/report"
    grep -Eq '^Trust-dependent claims: +0$' "$run/report"
    grep -Eq '^Unresolved obligations: +0$' "$run/report"
    if grep -Eq '__cppl_|\b(law|proves|verified|expects|ensures|where|forall|exists)\b' "$run/records.ii"; then
        exit 1
    fi
    "$run/records"
    "$CLANG" "-std=$standard" -x c++-cpp-output -pedantic-errors -Werror "$run/records.ii" -o "$run/record-native"
    "$run/record-native"

    "$CPPL" "-std=$standard" -c "$run/library.cpp" -o "$run/library.o" "--cppl-emit-interface=$run/api.cppli"
    "$CPPL" "-std=$standard" -c "$run/client.cpp" -o "$run/client.o" \
        "--cppl-import-interface=$run/api.cppli" --cppl-trust-report > "$run/client.report"
    grep -Eq '^Function contracts imported: +1$' "$run/client.report"
    grep -Eq '^  relying on imported contracts: +1$' "$run/client.report"
    grep -Eq '^Call preconditions proven: +1$' "$run/client.report"
    "$CLANG" "$run/library.o" "$run/client.o" -o "$run/linked"
    "$run/linked"
    if "$CPPL" "-std=$standard" -c "$run/mismatch.cpp" -o "$run/mismatch.o" \
        "--cppl-import-interface=$run/api.cppli" > "$run/mismatch.log" 2>&1; then
        exit 1
    fi
    grep -Fq "the contract this translation unit declares for 'carry' is not the one" "$run/mismatch.log"
    grep -Fq 'TUBOUND-004' "$run/mismatch.log"
    test ! -e "$run/mismatch.o"
done

# SPEC: ERASE-003
# A dependent type written over several lines, or followed by more of the
# program on its own line, leaves everything after it where it was written:
# the program reads its own lines and columns.
cat > "$run/positions.cpp" <<'CPP'
type Index(unsigned n) = unsigned where (self < n);
verified unsigned spread(const unsigned n,
    const Index<
        n> i,
    const unsigned m)
    ensures (result < n)
{
    return i + 0u * m;
}
verified auto below(const unsigned n,
       const unsigned i)
    -> const Index<
          n
       >
    expects (i < n)
{
    return i;
}
int line() { return __LINE__; }
verified unsigned within(const unsigned n, const Index<n> i) ensures (result < n) { return i; } int column() { return __builtin_COLUMN(); }
int main() {
    if (spread(3u, 2u, 1u) != 2u || below(4u, 1u) != 1u || within(2u, 1u) != 1u) { return 1; }
    if (line() != 19) { return 2; }
    return column() == 119 ? 0 : 3;
}
CPP
"$CPPL" -std=c++20 "$run/positions.cpp" -o "$run/positions"
"$run/positions"
echo 'parameters and results refined by earlier parameters proven in every language mode, and erased without a trace'
