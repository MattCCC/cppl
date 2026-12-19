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
CPPL="$1"
WORK="$3"
mkdir -p "$WORK"
run=$(mktemp -d "$WORK/trusted.XXXXXX")

# A program this implementation must accept, with its trust report.
accept() {
    local name="$1"
    cat > "$run/$name.cpp"
    echo 'int main() { return 0; }' >> "$run/$name.cpp"
    if ! "$CPPL" -std=c++20 --cppl-trust-report "$run/$name.cpp" -o "$run/$name" \
        > "$run/$name.log" 2>&1; then
        echo "a valid trusted declaration was refused: $name" >&2
        cat "$run/$name.log" >&2
        exit 1
    fi
}

# A program this implementation must refuse, and the reason it must give.
refuse() {
    local name="$1" pattern="$2"
    cat > "$run/$name.cpp"
    echo 'int main() { return 0; }' >> "$run/$name.cpp"
    if "$CPPL" -std=c++20 --cppl-trust-report "$run/$name.cpp" -o "$run/$name" \
        > "$run/$name.log" 2>&1; then
        echo "an invalid trusted declaration was accepted: $name" >&2
        cat "$run/$name.log" >&2
        exit 1
    fi
    test ! -e "$run/$name"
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
proof local(unsigned x) proves (x == 0u -> x == 0u) {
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

refuse an_assumption_with_a_written_proof 'nothing to discharge' <<'CPP'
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

echo 'trusted assumptions: recorded, never proven'
