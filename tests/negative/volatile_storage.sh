#!/usr/bin/env bash
# SPEC: CXXTYPE-001, EXPR-006, SPECEXPR-001, REFINE-042, VERIFIED-038
#
# What a read of volatile storage yields may change by means no statement of the
# program shows (SPEC.md E.21). Other than a local sample of an integer
# reference (COVERAGE-048), these reads are refused in bodies and clauses,
# whether the qualifier stands on a scalar, a member, an element, the class they
# are part of or an alias of it, and whether Clang shows the read by a conversion,
# by an update or by nothing, as in braces. A plain write is an effect: what was
# known of the storage it may reach is not known after it. An operand that is not
# evaluated reads nothing.
set -euo pipefail

CPPL="$1"
FIXTURES="$2"
WORK="$3"
RECHECK="$5"

# shellcheck source=../support/fixture_outcomes.sh
source "$(dirname "$0")/../support/fixture_outcomes.sh"

mkdir -p "$WORK"
run=$(mktemp -d "$WORK/volatile-storage.XXXXXX")

accept volatile_storage
refuse subset/x066_volatile \
    2:19 "a const_cast at line 5 removes volatile: the resulting access cannot sample a volatile object"

unseen=": the object is volatile, so its value may change by means no statement of the program shows (SPEC.md E.21)"
converted() {
    printf '%s' "implicit conversion from '$1' to '$2' is not modeled$unseen"
}
word="$(converted 'const volatile unsigned int' 'unsigned int')"
updated="an update reads what it writes, and a read of an object of type 'volatile int' is not modeled$unseen"
braced="type 'const volatile unsigned int' is not modeled"
refuse volatile_storage/reads \
    26:15 "$word" 33:15 "$word" 40:15 "$word" 47:15 "$word" 54:15 "the pointee of 'p' is not modeled" \
    61:15 "$word" 68:15 "$word" 75:15 "$word" 82:15 "the pointee of 'p' is not modeled" \
    90:19 "$word" 100:19 "$word" 110:14 "$(converted 'const volatile int' 'int')" \
    121:19 "$(converted 'volatile unsigned int' 'unsigned int')" 129:15 "$updated" 137:15 "$updated" \
    145:15 "$word" 153:31 "$word" \
    165:15 "$braced" 173:15 "$braced" 181:15 "$braced" \
    189:15 "a read of an object of type 'const volatile unsigned int' is not modeled$unseen" \
    196:19 "type 'volatile unsigned int' is not modeled"

unproven() {
    printf '%s' "return path '$1 path 1' does not satisfy its contract"
}
refuse volatile_storage/facts \
    18:12 "$(unproven known_of_an_alias)" 27:12 "$(unproven known_of_a_member)" \
    43:12 "$(unproven known_before_a_call)" \
    50:16 "this value is not shown to satisfy refinement type 'Positive'"

# A load into an automatic object introduces one fresh value per load.
# Each use of that local sees its own version until a write changes it.
mkdir -p "$run/negative"
printf '%s\n' 'verified bool one(const volatile unsigned& port) ensures(result) {
    const unsigned once = port;
    return once == once;
}
verified unsigned recorded(const volatile unsigned& port) ensures(result == 0u) {
    unsigned local = port;
    return local - local;
}
verified bool separate(const volatile unsigned& port) ensures(result) {
    const unsigned x = port;
    const unsigned y = port;
    return x == y || x != y;
}
int main() {
    volatile unsigned port = 5u;
    return one(port) && recorded(port) == 0u && separate(port) ? 0 : 1;
}' > "$run/samples.cpp"
printf '%s\n' 'verified bool independent(const volatile unsigned& port) ensures(result) {
    const unsigned first = port;
    const unsigned second = port;
    return first == second;
}
verified unsigned unconstrained(const volatile unsigned& port) ensures(result == 0u) {
    const unsigned once = port;
    return once;
}
verified unsigned division(const volatile unsigned& port) ensures(true) {
    const unsigned once = port;
    return 12u / once;
}
verified unsigned stated(const volatile unsigned& port) ensures(result == port) {
    const unsigned once = port;
    return once;
}
type Tiny = unsigned where(self < 5u);
verified unsigned refined(const volatile unsigned& port) ensures(result < 5u) {
    Tiny once = port;
    return once;
}' > "$run/negative/bad_samples.cpp"
printf '%s\n' 'verified unsigned read_once(const volatile unsigned& port) ensures(true) {
    const unsigned once = port;
    return once;
}
verified unsigned twice(unsigned& x) ensures(result == 0u) {
    unsigned a = read_once(x);
    unsigned b = read_once(x);
    return a - b;
}
verified unsigned unassigned() ensures(true) {
    unsigned x;
    return read_once(x);
}
pure unsigned observable(const volatile unsigned& port) {
    const unsigned once = port;
    return once;
}
verified unsigned bad_conversion(const volatile unsigned& port) ensures(true) {
    unsigned char c = port;
    return c;
}' > "$run/negative/port_caller.cpp"
FIXTURES="$run" accept samples
FIXTURES="$run" refuse bad_samples \
    4:5 "$(unproven independent)" 8:5 "$(unproven unconstrained)" \
    12:12 "division by zero" 14 "$word" 19:19 "$word"
FIXTURES="$run" refuse port_caller \
    5:19 "$braced" 10:19 "$braced" 14:15 "it observes volatile storage" 18:19 "$word"
"$CPPL" -std=c++23 -fsyntax-only "$run/samples.cpp" --cppl-trust-report \
    "--cppl-emit-projection=$run/erased.cpp" > "$run/samples.report"
grep -Eq '^Assumption-free claims: +3$' "$run/samples.report"
grep -Eq '^Unresolved obligations: +0$' "$run/samples.report"
"$4" -std=c++23 -x c++-cpp-output -O0 -S -emit-llvm "$run/erased.cpp" -o "$run/loads.ll"
test "$(grep -c 'load volatile i' "$run/loads.ll")" = 4
echo "volatile samples are independent and an aliasing write invalidates prior facts"
