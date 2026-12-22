#!/usr/bin/env bash
# SPEC: CORPUS-015
# The trusted boundary: an assumption the author states explicitly, recorded
# rather than proved (SPEC.md 27, TRUST.md 25).
#
# `trusted` is the escape hatch for a fact C++L cannot establish - an external
# API contract, an OS guarantee. It is not a weaker kind of proof. These cases
# pin that it stays an escape hatch: it is never reported as proven, it is
# always named in the trust report, and it closes no obligation that no proof
# names it for. What a proof derives from one is reported as resting on it;
# `e2e/trust_closure.sh` covers that.
set -euo pipefail
# shellcheck source=../support/parallel.sh
source "$(dirname "$0")/../support/parallel.sh"
CPPL="$1"
WORK="$3"
mkdir -p "$WORK"
run=$(mktemp -d "$WORK/trusted.XXXXXX")
cases_begin "$run/cases"

# A program this implementation must accept, with its trust report.
accept() {
    local name="$1"
    cat > "$run/$name.cpp"
    printf 'int main() { %s }\n' "${2:-return 0;}" >> "$run/$name.cpp"
    if ! "$CPPL" -std=c++20 --cppl-trust-report "$run/$name.cpp" -o "$run/$name" \
        > "$run/$name.log" 2>&1; then
        echo "a valid trusted declaration was refused: $name" >&2
        cat "$run/$name.log" >&2
        exit 1
    fi
}

# Read the input here. Each independent refusal has its own files and
# the parallel runner supplies no standard input to its workers.
refuse() {
    local name="$1"
    cat > "$run/$name.cpp"
    echo 'int main() { return 0; }' >> "$run/$name.cpp"
    case_run check_refusal "$name" "$2"
}

check_refusal() {
    local name="$1" pattern="$2" status=0
    "$CPPL" -std=c++20 --cppl-trust-report "--cppl-emit-trust-report=$run/$name.json" \
        "$run/$name.cpp" -o "$run/$name" > "$run/$name.log" 2>&1 || status=$?
    if [ "$status" -ne 1 ] || [ -e "$run/$name" ] || [ -e "$run/$name.json" ] ||
        grep -Eq 'PROVEN|C\+\+L Trust Report|\[internal\]' "$run/$name.log"; then
        echo "$name did not fail cleanly (exit $status)" >&2
        cat "$run/$name.log" >&2
        exit 1
    fi
    if ! grep -Eq "$pattern" "$run/$name.log"; then
        echo "$name was refused for an unexpected reason:" >&2
        cat "$run/$name.log" >&2
        exit 1
    fi
}

# What the trust report must say about the program just accepted.
reports() {
    local name="$1" pattern="$2"
    if ! grep -Eq "$pattern" "$run/$name.log"; then
        echo "the trust report for $name does not state: $pattern" >&2
        cat "$run/$name.log" >&2
        exit 1
    fi
}

# --- An assumption is recorded, not proved -----------------------------------

accept an_assumption_is_accepted <<'CPP'
trusted law external_guarantee(unsigned x) proves (x + 0u == x);
CPP

reports an_assumption_is_accepted 'Laws trusted: +1'
reports an_assumption_is_accepted 'assumed: +external_guarantee'
reports an_assumption_is_accepted 'Trusted external axioms: +1'

# SPEC: TRUSTED-003, TRUSTED-008, TRUSTED-009. The local proof binder wins
# before global evidence lookup. Neither permission enters the proof.
accept local_evidence <<'CPP'
trusted law access_range(unsigned* p) proves (readable(p));
trusted law access_range(int* p) proves (writable(p));
proof local(unsigned x) proves (x == 0u ==> x == 0u) {
    assume access_range : x == 0u;
    exact access_range;
}
CPP
reports local_evidence 'Proof declarations proven: +1'
reports local_evidence 'Unused trusted laws: +2'

# SPEC: DEP-006, TRUSTED-003, TRUSTED-005, VERIFIED-044. The indexed
# parameter restricts the count, independently of the external permission.
accept indexed_access <<'CPP'
type AtLeast(int n) = int where (n <= self);
trusted law window(int lo, AtLeast<lo> count, unsigned* p)
    expects (lo >= 0)
    proves (readable(p, count));
CPP
reports indexed_access 'assumed: +window .*membership in AtLeast\(lo, count\).*lo >= 0.*readable\(p, count\)'
reports indexed_access '^Laws trusted: +1$'
reports indexed_access '^Laws proven: +0$'
reports indexed_access '^Trust-dependent claims: +0$'
reports indexed_access '^Unused trusted laws: +1$'
"$run/indexed_access"

# Keep the declaration, capability location and erased types fixed. Equivalent
# parentheses leave the resolved domain alone. A different lower bound must
# change the identity even when both declarations are well formed.
window_identity() {
    sed -nE 's/^  assumed: +window .*identity ([0-9a-f]{16}),.*/\1/p' "$run/indexed_access.log"
}
original=$(window_identity)
test -n "$original"
accept indexed_access <<'CPP'
type AtLeast(int n) = int where (n <= self);
trusted law window(int lo, AtLeast<(lo)> count, unsigned* p)
    expects (lo >= 0)
    proves (readable(p, count));
CPP
test "$(window_identity)" = "$original"
accept indexed_access <<'CPP'
type AtLeast(int n) = int where (n <= self);
trusted law window(int lo, AtLeast<(lo / 2)> count, unsigned* p)
    expects (lo >= 0)
    proves (readable(p, count));
CPP
test -n "$(window_identity)"
test "$(window_identity)" != "$original"

refuse indexed_access_negative 'trusted memory law window extent 1' <<'CPP'
type AtLeast(int n) = int where (n <= self);
trusted law window(int lo, AtLeast<lo> count, unsigned* p)
    proves (writable(p, count));
CPP

# No explicit premise or count can hide an undefined parameter index.
refuse undefined_index 'trusted memory law window parameter domain' <<'CPP'
type Index(unsigned n) = unsigned where (self < n);
trusted law window(unsigned n, unsigned d, Index<(n / d)> i, unsigned* p)
    proves (readable(p));
CPP

refuse later_premise 'trusted memory law window parameter domain' <<'CPP'
type Index(unsigned n) = unsigned where (self < n);
trusted law window(unsigned n, unsigned d, Index<(n / d)> i, unsigned* p)
    expects (d != 0u)
    proves (readable(p));
CPP

# SPEC: STATUSPROMO-001
# It is an assumption, so it is never counted among the proven laws.
reports an_assumption_is_accepted 'Laws proven: +0'

# The report names where the assumption was made, so it can be audited.
reports an_assumption_is_accepted 'an_assumption_is_accepted\.cpp:1'

# Nothing rests on it, and the report says that too rather than leaving it to
# be inferred (TRUST.md 36.2).
reports an_assumption_is_accepted '^Trust-dependent claims: +0$'
reports an_assumption_is_accepted '^Unused trusted laws: +1$'
reports an_assumption_is_accepted '^  unused: +external_guarantee \('

# --- Trust is explicit, never inferred ---------------------------------------

# The same proposition without `trusted` owes a proof like any other law.
refuse an_ordinary_law_still_owes_a_proof 'does not establish|not proven|unresolved' <<'CPP'
law unprovable(unsigned x) proves (x + 1u == x);
CPP

# An author may assume something false. That is the point of an escape hatch:
# C++L records the choice instead of silently refusing or silently proving it.
accept an_assumption_may_be_false <<'CPP'
trusted law wrong(unsigned x) proves (x + 1u == x);
CPP

reports an_assumption_may_be_false 'Laws trusted: +1'
reports an_assumption_may_be_false 'Laws proven: +0'

# --- Assuming and proving the same law is a contradiction --------------------

# SPEC: TRUSTED-001, TRUSTED-005. Point to the conflicting proof and
# the declaration that made the Law an assumption.
refuse an_assumption_with_a_written_proof ":2:7: error \[unsupported-semantics\]: proof 'assumed_proof' targets trusted law 'assumed' and has nothing to discharge" <<'CPP'
trusted law assumed(unsigned x) proves (x + 0u == x);
proof assumed_proof(unsigned x) proves (assumed(x)) { refl; }
CPP

# --- `trusted` stays contextual ----------------------------------------------

accept trusted_is_an_ordinary_identifier <<'CPP'
int trusted = 3;
CPP

reports trusted_is_an_ordinary_identifier 'Laws trusted: +0'

# A unit with no assumption reports none, because that is true of it.
accept a_unit_with_no_assumption <<'CPP'
law provable(unsigned x) proves (x + 0u == x);
CPP

reports a_unit_with_no_assumption 'Laws trusted: +0'
reports a_unit_with_no_assumption 'Trusted external axioms: +0'
reports a_unit_with_no_assumption '^Trust-dependent claims: +0$'
reports a_unit_with_no_assumption '^Unused trusted laws: +0$'

# --- Without being named, a trusted law is used by nothing ------------------

# The same proposition is proven here by the compiler's own strategy. Declaring
# it trusted beside that does not make the proof rest on it: only a proof
# statement naming the law does (SPEC.md PROOFSRC-005).
accept an_assumption_beside_an_independent_proof <<'CPP'
trusted law assumed(unsigned x) proves (x + 0u == x);
law independent(unsigned x) proves (x + 0u == x);
CPP

reports an_assumption_beside_an_independent_proof '^Laws proven: +1$'
reports an_assumption_beside_an_independent_proof '^Trust-dependent claims: +0$'
reports an_assumption_beside_an_independent_proof '^  unused: +assumed \('

# --- A trusted law must be a unit-level declaration --------------------------

refuse an_assumption_inside_a_function 'namespace scope' <<'CPP'
void f() { trusted law local(unsigned x) proves (x + 0u == x); }
CPP

# SPEC: TRUSTED-002, TRUSTED-007, TRUSTED-010, VERIFIED-038, VERIFIED-047
# A request is local, follows verified calls and is absent from the native program.
# shellcheck source=../support/equivalence.sh
source "$(dirname "$0")/../support/equivalence.sh"
cat > "$run/plain.cpp" <<'CPP'
unsigned first(unsigned count, const unsigned* data) { return data[0] & 255u; }
unsigned wrapper(const unsigned* data) { return first(1u, data); }
void clear(unsigned* p) { *p = 0u; }
void reset(unsigned* p) { clear(p); }
int readable(unsigned x) { return x == 0u ? 0 : 1; }
int main() {
    unsigned x = 257;
    if (wrapper(&x) != 1u)
        return 2;
    reset(&x);
    return readable(x);
}
CPP
for standard in c++17 c++20 c++23 c++26; do
    "$CPPL" "-std=$standard" "$2/trusted_memory_use.cpp" -o "$run/use" --cppl-trust-report \
        "--cppl-emit-trust-report=$run/use.json" "--cppl-emit-projection=$run/erased.cpp" > "$run/use.log"
    "$run/use"
    reports use '^Trust-dependent claims: +3$'
    reports use '^Unused trusted laws: +0$'
    reports use 'by source\(data, count\).*named directly'
    reports use 'by source\(data, count\).*through a proof or verified call'
    reports use 'by sink\(p\).*named directly'
    grep -q '"version": 3' "$run/use.json"
    test "$(grep -c '"request":' "$run/use.json")" -eq 3
    assembly "$run/plain" "$4" "-std=$standard" -O2 "$run/plain.cpp"
    assembly "$run/native" "$CPPL" "-std=$standard" -O2 "$2/trusted_memory_use.cpp"
    same_code "trusted memory erasure $standard" "$run/plain" "$run/native"
    if grep -Eq 'by (source|sink)|trusted law|writable\(' "$run/erased.cpp"; then
        exit 1
    fi
    grep -Fq 'return readable(x)' "$run/erased.cpp"
done

# SPEC: TUBOUND-006. Each re-export keeps the use and declaration identity.
"$CPPL" -std=c++20 -c "$2/trusted_memory_use.cpp" -o "$run/use.o" "--cppl-emit-interface=$run/use.cppli"
cat > "$run/middle.cpp" <<'CPP'
verified unsigned wrapper(const unsigned* data) ensures (result <= 255u);
verified unsigned middle(const unsigned* data) ensures (result <= 255u) { return wrapper(data); }
CPP
"$CPPL" -std=c++20 -c "$run/middle.cpp" -o "$run/middle.o" "--cppl-import-interface=$run/use.cppli" \
    "--cppl-emit-interface=$run/middle.cppli"
cat > "$run/client.cpp" <<'CPP'
verified unsigned middle(const unsigned* data) ensures (result <= 255u);
verified unsigned client(const unsigned* data) ensures (result <= 255u) { return middle(data); }
CPP
"$CPPL" -std=c++20 -c "$run/client.cpp" -o "$run/client.o" "--cppl-import-interface=$run/use.cppli" \
    "--cppl-import-interface=$run/middle.cppli" --cppl-trust-report > "$run/client.log"
reports client 'rests on readable.*by source.*through the imported'
reports client '^Trust-dependent claims: +1$'

for profile in memory-safe memory-safe-strict; do
    if "$CPPL" -std=c++20 "--cppl-profile=$profile" -c "$2/trusted_memory_use.cpp" \
        -o "$run/forbidden.o" > "$run/profile.log" 2>&1; then
        exit 1
    fi
    grep -q 'cannot certify a trusted memory request' "$run/profile.log"
done

refuse missing_premise 'by window premise' <<'CPP'
trusted law window(unsigned* q, unsigned n) expects (n < 4u) proves (readable(q, n));
verified unsigned f(unsigned* p, unsigned n) ensures (result == 1u) {
    readable(p, n) by window(p, n);
    return 1u;
}
CPP
refuse overdraw 'by window extent' <<'CPP'
trusted law window(unsigned* q) proves (readable(q));
verified unsigned f(unsigned* p) ensures (result == 1u) {
    readable(p, 2u) by window(p);
    return 1u;
}
CPP
refuse zero_grant 'element index' <<'CPP'
trusted law window(unsigned* q) proves (readable(q));
verified unsigned f(unsigned* p) ensures (result <= 255u) {
    readable(p, 0u) by window(p);
    return *p & 255u;
}
CPP
refuse wrong_subject 'does not match the permission' <<'CPP'
trusted law window(unsigned* q) proves (readable(q));
verified unsigned f(unsigned* p, unsigned* q) ensures (result <= 255u) {
    readable(p) by window(q);
    return *p & 255u;
}
CPP
refuse wrong_direction 'does not match the permission' <<'CPP'
trusted law window(unsigned* q) proves (writable(q));
verified unsigned f(unsigned* p) ensures (result <= 255u) {
    readable(p) by window(p);
    return *p & 255u;
}
CPP
refuse wrong_type 'identical by-value type' <<'CPP'
trusted law window(const unsigned* q) proves (readable(q));
verified unsigned f(unsigned* p) ensures (result <= 255u) {
    readable(p) by window(p);
    return *p & 255u;
}
CPP
refuse logical_law 'requires one trusted memory Law' <<'CPP'
trusted law window(unsigned x) proves (x == x);
verified unsigned f(unsigned* p, unsigned x) ensures (result <= 255u) {
    readable(p) by window(x);
    return *p & 255u;
}
CPP
refuse late_law 'unambiguous earlier trusted memory Law' <<'CPP'
verified unsigned f(unsigned* p) ensures (result <= 255u) {
    readable(p) by window(p);
    return *p & 255u;
}
trusted law window(unsigned* q) proves (readable(q));
CPP

refuse unsafe_revocation 'no longer holds after the unsafe block' <<'CPP'
trusted law window(unsigned* q) proves (readable(q));
void release(unsigned*) {}
verified unsigned f(unsigned* p) ensures (result <= 255u) {
    readable(p) by window(p);
    unsafe { release(p); }
    return *p & 255u;
}
CPP
refuse no_implicit_grant 'which was not established' <<'CPP'
trusted law window(unsigned* q) proves (readable(q));
verified unsigned f(unsigned* p) ensures (result <= 255u) {
    return *p & 255u;
}
CPP
refuse wrong_arity 'matching arity' <<'CPP'
trusted law window(unsigned* q) proves (readable(q));
verified unsigned f(unsigned* p) ensures (result <= 255u) {
    readable(p) by window(p, p);
    return *p & 255u;
}
CPP
refuse negative_prefix 'by window extent' <<'CPP'
trusted law window(unsigned* q) proves (readable(q));
verified unsigned f(unsigned* p) ensures (result == 1u) {
    readable(p, -1) by window(p);
    return 1u;
}
CPP
refuse call_overdraw 'not proven' <<'CPP'
trusted law window(unsigned* q) proves (writable(q, 4u));
verified void clear(unsigned* p) expects (writable(p, 2u)) { *p = 0u; }
verified void f(unsigned* p) ensures (true) {
    writable(p) by window(p);
    clear(p);
}
CPP

# SPEC: TRUSTED-002, TRUSTED-010, VERIFIED-038, VERIFIED-047, MEM-003
# A prefix may have several requests. Even a zero-length application of
# the same Law on another parameter must be recorded at its own site.
accept prefixes 'unsigned a[3] = {3, 5, 7}; return update(a, a + 1) != 6u || a[1] != 6u;' <<'CPP'
trusted law source(unsigned* p) proves (readable(p, 2u));
trusted law sink(unsigned* p) proves (writable(p, 3u));
verified unsigned update(unsigned* a, unsigned* other) ensures (result == 6u) {
    readable(a, 2ull) by source(a);
    readable(other, 0) by source(other);
    writable(a, 2) by sink(a);
    *(a + 1) = 6u;
    return *(1 + a);
}
CPP
"$run/prefixes"
reports prefixes '^Laws trusted: +2$'
reports prefixes '^Unused trusted laws: +0$'
reports prefixes '^Trust-dependent claims: +1$'
reports prefixes 'by source\(a\).*named directly'
reports prefixes 'by source\(other\).*named directly'
reports prefixes 'by sink\(a\).*named directly'

# The supplied extent is not the requested extent. A wider read of the
# same place cannot authorize a one-past write.
refuse shorter_write 'update element index' <<'CPP'
trusted law sink(unsigned* p) proves (writable(p, 3u));
verified void update(unsigned* a) expects (readable(a, 3u)) {
    writable(a, 2u) by sink(a);
    const unsigned before = a[2];
    *(2 + a) = before;
}
CPP
refuse wide_prefix 'by window extent' <<'CPP'
trusted law window(unsigned* p) proves (readable(p, 2u));
verified void f(unsigned* p) ensures (true) {
    readable(p, 4294967297ull) by window(p);
}
CPP
refuse undefined_prefix 'to prove: d != 0$' <<'CPP'
trusted law window(unsigned* p) proves (readable(p, 2u));
verified void f(unsigned* p, unsigned d) ensures (true) {
    readable(p, 2u / d) by window(p);
}
CPP

# SPEC: TRUSTED-009, TRUSTED-010. Evidence is resolved at entry, even
# when no statement goes on to read the requested storage.
refuse wrong_namespace 'the trusted Law must be in the same namespace' <<'CPP'
namespace device {
trusted law window(unsigned* p) proves (readable(p));
}
verified void f(unsigned* p) ensures (true) {
    readable(p) by window(p);
}
CPP
refuse ambiguous_request 'unambiguous earlier trusted memory Law' <<'CPP'
trusted law window(unsigned* p) proves (readable(p));
trusted law window(int* p) proves (readable(p));
verified void f(unsigned* p) ensures (true) {
    readable(p) by window(p);
}
CPP
refuse expression_argument 'must name a function parameter' <<'CPP'
trusted law window(unsigned* p, unsigned n) proves (readable(p, n));
verified void f(unsigned* p, unsigned n) ensures (true) {
    readable(p, n) by window(p, n + 0u);
}
CPP
refuse reference_argument 'identical by-value type' <<'CPP'
trusted law window(unsigned* p, unsigned n) proves (readable(p, n));
verified void f(unsigned* p, const unsigned& n) ensures (true) {
    readable(p) by window(p, n);
}
CPP

# SPEC: VERIFIED-043, TRUSTED-010. A verified call transmits the
# dependency on the Law, never its body-local access rights.
refuse caller_read "requires 'readable\(p\)', which was not established" <<'CPP'
trusted law window(unsigned* p) proves (readable(p));
verified unsigned read_once(unsigned* p) ensures (result <= 255u) {
    readable(p) by window(p);
    return *p & 255u;
}
verified unsigned caller(unsigned* p) ensures (result <= 255u) {
    const unsigned first = read_once(p);
    return first & *p;
}
CPP

cases_end
reports an_assumption_with_a_written_proof ":1:13: note: remove 'trusted' to prove it, or remove the proof to assume it"
reports undefined_prefix "by window' is not shown to have defined behavior"
echo 'trusted assumptions: recorded, never proven'
