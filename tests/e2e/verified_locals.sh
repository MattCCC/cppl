#!/usr/bin/env bash
set -euo pipefail
CPPL="$1"
FIXTURES="$2"
WORK="$3"
CLANG="$4"
mkdir -p "$WORK"
run=$(mktemp -d "$WORK/verified-locals.XXXXXX")
# SPEC: EDGECASE-004, ARITH-008, STORAGE-002, ERASE-003
printf '%s\n' 'verified long long widened(unsigned x) ensures (result == x) {
    unsigned local = x;
    const long long& saved = (local);
    local = 8u;
    return saved;
}
verified long long same_width() ensures (result == 3ll) {
    long long x = 3ll;
    const unsigned long long& saved = x;
    x = 9ll;
    return saved;
}
using Word = unsigned;
verified unsigned alias() ensures (result == 9u) {
    unsigned x = 2u;
    const Word& saved = x;
    x = 9u;
    return saved;
}
verified long long distinct_types() ensures (result == 4ll) {
    long x = 4l;
    const long long& saved = x;
    x = 10l;
    return saved;
}
int main() { return widened(7u) == 7ll && same_width() == 3ll && alias() == 9u && distinct_types() == 4ll ? 0 : 1; }' > "$run/references.cpp"
for standard in c++17 c++20 c++23 c++26; do
    "$CPPL" "-std=$standard" "$run/references.cpp" -o "$run/converted" \
        --cppl-trust-report "--cppl-emit-projection=$run/converted.cpp" > "$run/converted.log"
    grep -Eq '^Assumption-free claims: +4$' "$run/converted.log"
    grep -Fq 'const long long& saved = x;' "$run/converted.cpp"
    "$run/converted"
    "$CLANG" "-std=$standard" -x c++-cpp-output "$run/converted.cpp" -o "$run/erased-references"
    "$run/erased-references"
    "$CPPL" "-std=$standard" "$FIXTURES/verified_locals.cpp" -o "$run/program" \
        --cppl-trust-report "--cppl-emit-projection=$run/runtime.cpp" > "$run/report"
    grep -Eq '^Function contracts proven: +24$' "$run/report"
    grep -Eq '^Call preconditions proven: +1$' "$run/report"
    grep -Eq '^Unresolved obligations: +0$' "$run/report"
    grep -Eq '^Trusted external axioms: +0$' "$run/report"
    "$run/program"
    grep -Fq 'unsigned y = x + 1u;' "$run/runtime.cpp"
    grep -Fq 'y = 7u;' "$run/runtime.cpp"
    grep -Fq 'unsigned y{x};' "$run/runtime.cpp"
    grep -Fzq $'    if (b)\n        x = 2u;' "$run/runtime.cpp"
    grep -Fq 'y = identity(x);' "$run/runtime.cpp"
    grep -Fq 'y *= 3ul;' "$run/runtime.cpp"
    grep -Fq '    y++;' "$run/runtime.cpp"
    if grep -Eq '\b(verified|ensures|expects|assert)\b' "$run/runtime.cpp"; then
        echo 'formal syntax or runtime checks survived erasure' >&2
        exit 1
    fi
    "$CLANG" "-std=$standard" -x c++-cpp-output -pedantic-errors -Werror \
        "$run/runtime.cpp" -o "$run/erased"
    "$run/erased"
done
echo 'locals, assignments and their calls verified without runtime changes'
