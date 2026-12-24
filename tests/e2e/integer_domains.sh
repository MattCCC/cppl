#!/usr/bin/env bash
# The proof-only mathematical integers @Z and @N (SPEC.md 19.1, RFC 0026):
# every claim of the fixture is proven by the formal core over the integer type
# of width 0, and the program the build produces has no trace of either domain.
set -euo pipefail
CPPL="$1"
FIXTURES="$2"
WORK="$3"
CLANG="$4"
mkdir -p "$WORK"
run=$(mktemp -d "$WORK/integer-domains.XXXXXX")
# SPEC: CXXTYPE-008, WORD-009
cat > "$run/domain-cast.hpp" <<'CPP'
law conversion(unsigned x) proves (@Z(x) >= 0);
CPP
cat > "$run/domain-nested.hpp" <<'CPP'
#include "domain-cast.hpp"
CPP
cat > "$run/domain-cast.cpp" <<'CPP'
#define Z(x, y) ((x) + (y))
#include "domain-nested.hpp"
int main() { return Z(2, 3) == 5 ? 0 : 1; }
CPP
cat > "$run/domain-types.hpp" <<'CPP'
#define NATURAL @N
law member(@Set<@Z> s, @Z x) proves (contains(s, x) == contains(s, x));
law mapping(@Map<@N, int> m) expects (contains(m, 0)) proves (at(m, 0) == at(m, 0));
CPP
cat > "$run/domain-macros.cpp" <<'CPP'
#define Z N
#define N 42
#define Set unsigned
#define Map char
#define Seq long
#include "domain-types.hpp"
#define PRINT_RAW(x) #x
#define PRINT(x) PRINT_RAW(x)
#define RANGE(Z) @Z
law size_is_natural(@Seq<int> xs) proves (size(xs) >= 0);
law successor(RANGE(unsigned) x, NATURAL n, EXACT y) proves (x + 1 > x && n >= 0 && y + 1 > y);
static_assert(N == 42 && Z == 42);
static_assert(sizeof(Seq) == sizeof(long) && sizeof(Set) == sizeof(unsigned) && sizeof(Map) == 1);
static_assert(sizeof(PRINT(@Map)) == sizeof("@Map"));
int main() { return PRINT(@Z)[1] == 'Z' && PRINT(N)[0] == '4' ? 0 : 1; }
CPP
# Clang accepts definitions from several driver forms, and /dev/stdin
# cannot be read again after the first expansion.
cat > "$run/pick.hpp" <<'CPP'
#define SECOND(first, second, ...) second
#define PICK(argument) SECOND(argument, 0, 0)
#define USE_Z PICK(@Z)
CPP
cat > "$run/pick.cpp" <<'CPP'
law consumed() proves (USE_Z == 0);
int main() { return 0; }
CPP
{
    cat "$run/pick.hpp"
    cat "$run/pick.cpp"
} | "$CPPL" -std=c++20 -x c++ '-DZ=0,1' /dev/stdin -o "$run/stream" --cppl-trust-report > "$run/stream.report"
grep -Eq '^Laws proven: +1$' "$run/stream.report"
"$run/stream"
printf '%s\n' 'int main() { return 7; }' | "$CPPL" -std=c++20 -x c++ /dev/stdin -o "$run/plain"
result=0
"$run/plain" || result=$?
[ "$result" = 7 ]
"$CPPL" -std=c++20 "--imacros=$run/pick.hpp" '-DZ=0,1' "$run/pick.cpp" -o "$run/forced" \
    --cppl-trust-report > "$run/forced.report"
grep -Eq '^Laws proven: +1$' "$run/forced.report"
"$run/forced"
# Literal header names keep their spelling even next to domain arguments.
echo '#define FOUND_HEADER 1' > "$run/@Z"
cat > "$run/header-name.cpp" <<'CPP'
#include "pick.hpp"
%:if __has_include(<@Z>) && !PICK(@Z)
%:include <@Z>
#else
#error missing literal header or expanded domain
#endif
law selected() proves (FOUND_HEADER == 1);
int main() { return FOUND_HEADER - 1; }
CPP
"$CPPL" -std=c++20 "-I$run" '-DZ=0,1' "$run/header-name.cpp" -o "$run/selected" \
    --cppl-trust-report > "$run/selected.report"
grep -Eq '^Laws proven: +1$' "$run/selected.report"
"$run/selected"
# SPEC: CXXTYPE-008. A trigraph can splice a domain before macro expansion.
cat > "$run/trigraph.hpp" <<'CPP'
#define SECOND(first, second, ...) second
#define PICK(argument) SECOND(argument, 0, 0)
law consumed() proves (PICK(@??/
Z) == EXPECTED);
CPP
cat > "$run/trigraph.cpp" <<'CPP'
#include "trigraph.hpp"
int main() { return 0; }
CPP
check_trigraph() {
    local expected=$1
    shift
    "$CPPL" "$@" '-DZ=0,1' "-DEXPECTED=$expected" "$run/trigraph.cpp" -o "$run/tri" \
        --cppl-trust-report > "$run/tri.report"
    grep -Eq '^Laws proven: +1$' "$run/tri.report"
    "$run/tri"
}
check_trigraph 0 -std=c++14
check_trigraph 0 -std=c++20 -trigraphs
check_trigraph 1 -std=c++14 -fno-trigraphs
# Clang's ordinary C++ inputs still admit caller-defined translations.
printf '%s\n' 'int main() { return 1; }' > "$run/plain-source.cpp"
printf '%s\n' 'int main() { ret??/' 'urn 0; }' > "$run/plain-actual.cpp"
cat > "$run/plain.json" <<JSON
{"version":0,"roots":[{"type":"file","name":"$run/plain-source.cpp","external-contents":"$run/plain-actual.cpp"}]}
JSON
"$CPPL" -std=c++20 -trigraphs -vfsoverlay "$run/plain.json" "$run/plain-source.cpp" -o "$run/overlaid"
"$run/overlaid"
for standard in c++17 c++20 c++23 c++26; do
    # SPEC: ARITH-008, CXXTYPE-006, CXXTYPE-012, CXXTYPE-014.
    "$CPPL" "-std=$standard" "$FIXTURES/domain_literal_signs.cpp" -o "$run/signs" \
        --cppl-trust-report "--cppl-emit-projection=$run/signs.cpp" > "$run/signs.report"
    grep -Eq '^Laws proven: +11$' "$run/signs.report"
    grep -Eq '^Function contracts proven: +1$' "$run/signs.report"
    grep -Eq '^Trusted external axioms: +0$' "$run/signs.report"
    grep -Eq '^Unresolved obligations: +0$' "$run/signs.report"
    "$run/signs"
    "$CLANG" "-std=$standard" -O2 "$run/signs.cpp" -o "$run/signs-erased"
    "$run/signs-erased"
    "$CPPL" "-std=$standard" '-DEXACT=@Z' "$run/domain-macros.cpp" --cppl-trust-report -o "$run/macros" > "$run/macro.report"
    grep -Eq '^Laws proven: +4$' "$run/macro.report"
    "$run/macros"
    # Even a domain consumed entirely by a macro must have been protected.
    "$CPPL" "-std=$standard" "$FIXTURES/domain_argument.cpp" -o "$run/argument" \
        --cppl-trust-report "--cppl-emit-projection=$run/argument.cpp" > "$run/argument.report"
    grep -Eq '^Laws proven: +2$' "$run/argument.report"
    grep -Eq '^Trusted external axioms: +0$' "$run/argument.report"
    "$run/argument"
    "$CLANG" "-std=$standard" -x c++-cpp-output -pedantic-errors -Werror "$run/argument.cpp" -o "$run/argument.erased"
    "$run/argument.erased"
    "$CPPL" "-std=$standard" "$run/domain-cast.cpp" -MD -MF "$run/cast.d" -MT cast \
        --cppl-trust-report -o "$run/cast" > "$run/cast.report" 2> "$run/cast.err"
    grep -Eq '^Laws proven: +1$' "$run/cast.report"
    grep -q '^cast:' "$run/cast.d"
    grep -q 'domain-cast.hpp' "$run/cast.d"
    if grep -q 'error:' "$run/cast.err"; then
        cat "$run/cast.err" >&2
        exit 1
    fi
    "$run/cast"

    "$CPPL" "-std=$standard" -ffp-contract=off "$FIXTURES/exact_products.cpp" -o "$run/products" \
        --cppl-trust-report "--cppl-emit-projection=$run/products.cpp" > "$run/products.report"
    grep -Eq '^Laws proven: +3$' "$run/products.report"
    grep -Eq '^Function contracts proven: +3$' "$run/products.report"
    grep -Eq '^Unresolved obligations: +0$' "$run/products.report"
    "$run/products"
    "$CLANG" "-std=$standard" -ffp-contract=off -x c++-cpp-output -pedantic-errors -Werror \
        "$run/products.cpp" -o "$run/products.erased"
    "$run/products.erased"
    "$CPPL" "-std=$standard" "$FIXTURES/integer_domains.cpp" -o "$run/program" \
        --cppl-trust-report "--cppl-emit-projection=$run/runtime.cpp" > "$run/report"
    grep -Eq '^Laws proven: +16$' "$run/report"
    grep -Eq '^Proof declarations proven: +1$' "$run/report"
    grep -Eq '^Function contracts proven: +4$' "$run/report"
    grep -Eq '^Defined operations proven: +1$' "$run/report"
    grep -Eq '^Unresolved obligations: +0$' "$run/report"
    grep -Eq '^Trusted solvers: +0$' "$run/report"
    grep -Eq '^Trusted external axioms: +0$' "$run/report"
    grep -Eq '^Formal core version: +cppl-core-0\.18\.0$' "$run/report"
    "$run/program"
    # Line markers name source files, whose paths may contain any word.
    program=$(grep -v '^# [0-9]' "$run/runtime.cpp")
    if grep -Eq '@|\$|\bbefore\b' <<< "$program"; then
        echo 'a mathematical domain survived erasure' >&2
        exit 1
    fi
    grep -Fq 'return a + b;' "$run/runtime.cpp"
    grep -Fq 'return a * 2u;' "$run/runtime.cpp"
    "$CLANG" "-std=$standard" -x c++-cpp-output -pedantic-errors -Werror \
        "$run/runtime.cpp" -o "$run/erased"
    "$run/erased"
    "$CPPL" "-std=$standard" "$FIXTURES/mathematical_collections.cpp" -o "$run/collections" \
        --cppl-trust-report "--cppl-emit-projection=$run/collections.cpp" > "$run/collections.report"
    grep -Eq '^Laws proven: +5$' "$run/collections.report"
    grep -Eq '^Proof declarations proven: +1$' "$run/collections.report"
    grep -Eq '^Unresolved obligations: +0$' "$run/collections.report"
    grep -Eq '^Trusted external axioms: +0$' "$run/collections.report"
    "$run/collections"
    if grep -v '^# [0-9]' "$run/collections.cpp" | { grep -Eq '@|\$math|\$Seq|\$Set|\$Map' && cat > /dev/null; }; then
        echo 'a mathematical collection survived erasure' >&2
        exit 1
    fi
    "$CLANG" "-std=$standard" -x c++-cpp-output -pedantic-errors -Werror \
        "$run/collections.cpp" -o "$run/collections.erased"
    "$run/collections.erased"
    "$CPPL" "-std=$standard" "$FIXTURES/collection_laws.cpp" -o "$run/laws" \
        --cppl-trust-report "--cppl-emit-projection=$run/laws.cpp" > "$run/laws.report"
    grep -Eq '^Laws proven: +14$' "$run/laws.report"
    grep -Eq '^Unresolved obligations: +0$' "$run/laws.report"
    grep -Eq '^Trusted external axioms: +0$' "$run/laws.report"
    "$run/laws"
    "$CLANG" "-std=$standard" -x c++-cpp-output -pedantic-errors -Werror "$run/laws.cpp" -o "$run/laws.erased"
    "$run/laws.erased"
    "$CPPL" "-std=$standard" "$FIXTURES/refinement_collection_membership.cpp" -o "$run/membership" \
        --cppl-trust-report "--cppl-emit-projection=$run/membership.cpp" > "$run/membership.report"
    grep -Eq '^Laws proven: +6$' "$run/membership.report"
    grep -Eq '^Unresolved obligations: +0$' "$run/membership.report"
    grep -Eq '^Trusted external axioms: +0$' "$run/membership.report"
    "$run/membership"
    if grep -v '^# [0-9]' "$run/membership.cpp" | { grep -Eq '@|\$math|\$Seq|\$Set|\$Map' && cat > /dev/null; }; then
        echo 'a refinement collection survived erasure' >&2
        exit 1
    fi
    "$CLANG" "-std=$standard" -x c++-cpp-output -pedantic-errors -Werror \
        "$run/membership.cpp" -o "$run/membership.erased"
    "$run/membership.erased"
    # SPEC: DEP-006, DEP-007. The indexed element predicates in these
    # collection laws refer to fixed values of enclosing binders.
    "$CPPL" "-std=$standard" "$FIXTURES/indexed_collections.cpp" -o "$run/indexed" \
        --cppl-trust-report "--cppl-emit-projection=$run/indexed.ii" > "$run/indexed.report"
    grep -Eq '^Laws proven: +40$' "$run/indexed.report"
    grep -Eq '^  assumption-free: +40$' "$run/indexed.report"
    grep -Eq '^Proof declarations proven: +7$' "$run/indexed.report"
    grep -Eq '^Function contracts proven: +4$' "$run/indexed.report"
    grep -Eq '^Unresolved obligations: +0$' "$run/indexed.report"
    "$run/indexed"
    if program=$(grep -v '^#' "$run/indexed.ii") && grep -Eq '@|\$math|\$Seq|\$Set|\$Map|__cppl_' <<< "$program"; then
        exit 1
    fi
    "$CLANG" "-std=$standard" -x c++-cpp-output -pedantic-errors -Werror "$run/indexed.ii" -o "$run/indexed.erased"
    "$run/indexed.erased"
    # SPEC: DEP-006, DEP-007, DEP-009, PURE-005, PURE-007, PURE-008, CXXTYPE-015, REFINE-015, CLASS-012.
    "$CPPL" "-std=$standard" "$FIXTURES/collection_bound_calls.cpp" -o "$run/limits" \
        --cppl-trust-report "--cppl-emit-projection=$run/limits.ii" > "$run/limits.report"
    grep -Eq '^Laws proven: +12$' "$run/limits.report"
    grep -Eq '^  assumption-free: +12$' "$run/limits.report"
    grep -Eq '^Function contracts proven: +5$' "$run/limits.report"
    grep -Eq '^Unresolved obligations: +0$' "$run/limits.report"
    "$run/limits"
    if grep -Eq '@Seq|[$]indexed|__cppl_' "$run/limits.ii"; then
        exit 1
    fi
    "$CLANG" "-std=$standard" -x c++-cpp-output -pedantic-errors -Werror "$run/limits.ii" -o "$run/limits.erased"
    "$run/limits.erased"
    # SPEC: PROOF-008, PROOF-011, PROOF-016, PROOFSRC-005
    # Written proofs over the same parameters.
    "$CPPL" "-std=$standard" "$FIXTURES/collection_proofs.cpp" -o "$run/written" \
        --cppl-trust-report "--cppl-emit-projection=$run/written.cpp" > "$run/written.report"
    grep -Eq '^Laws proven: +1$' "$run/written.report"
    grep -Eq '^ +by a written proof: +1$' "$run/written.report"
    grep -Eq '^Proof declarations proven: +10$' "$run/written.report"
    grep -Eq '^Unresolved obligations: +0$' "$run/written.report"
    grep -Eq '^Trusted external axioms: +0$' "$run/written.report"
    "$run/written"
    "$CLANG" "-std=$standard" -x c++-cpp-output -pedantic-errors -Werror "$run/written.cpp" -o "$run/written.erased"
    "$run/written.erased"
done
echo 'exact integer and collection reasoning verified with no runtime representation'
