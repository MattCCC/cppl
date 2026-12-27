#!/usr/bin/env bash
# References and pointers out of a verified function, and temporaries bound to
# references in one (SPEC.md 16, Annex Z.4 and Z.5). A reference result is an
# alias of storage that must outlive the call. A direct return of the
# same const reference still owes the call precondition and live storage.
# A pointer result carries only what its contract states, and no contract
# states a capability over one: a result the contract says is not null is
# still not readable. A temporary bound to a local reference lives as long as
# the reference, and its value is the one computed, never more. The accepted
# twins are in tests/e2e/reference_results.sh.
set -euo pipefail

CPPL="$1"
WORK="$3"

mkdir -p "$WORK"
run=$(mktemp -d "$WORK/reference-results.XXXXXX")

fail() {
    echo "$1" >&2
    exit 1
}

unit=""
expected=()
begin() {
    unit="$1"
    expected=()
    : > "$run/$unit.cpp"
}

# at <first> <text>: the line:column of the first of the lines from <first>
# on that holds <text>, and where on it <text> starts.
at() {
    awk -v from="$1" -v text="$2" 'NR >= from && index($0, text) { print NR ":" index($0, text); exit }' \
        "$run/$unit.cpp"
}

# case <name> <where> <reason>: the case <name> follows on stdin. It is refused
# at the first of its lines that holds <where>, where <where> starts, for
# <reason>.
case_of() {
    local name="$1" where="$2" reason="$3" first
    first=$(($(wc -l < "$run/$unit.cpp") + 1))
    cat >> "$run/$unit.cpp"
    expected+=("$unit.cpp:$(at "$first" "$where"): error [$reason")
    [ -n "$name" ]
}

check() {
    local log="$run/$unit.log" status=0 diagnostic errors
    echo 'int main() { return 0; }' >> "$run/$unit.cpp"
    (cd "$run" && "$CPPL" -std=c++20 -c "$unit.cpp" -o "$unit.o") > "$log" 2>&1 || status=$?
    # A refusal is an ordinary failure; a crash or a missing tool is not one.
    [ "$status" -eq 1 ] || { cat "$log" >&2; fail "unit '$unit' ended with status $status, not a refusal"; }
    [ ! -e "$run/$unit.o" ] || fail "an object was written for unit '$unit'"
    if grep -qE 'PROVEN|C\+\+L Trust Report' "$log"; then
        cat "$log" >&2
        fail "unit '$unit' was described as proven"
    fi
    for diagnostic in "${expected[@]}"; do
        grep -qxF -- "$diagnostic" "$log" || { cat "$log" >&2; fail "not refused for the stated reason: $diagnostic"; }
    done
    errors=$(grep -c 'error \[' "$log")
    [ "$errors" -eq "${#expected[@]}" ] || { cat "$log" >&2; fail "unit '$unit': $errors errors for ${#expected[@]} cases"; }
    echo "unit '$unit': ${#expected[@]} cases refused, each for its stated reason"
}

alias_of() {
    echo "unsupported-semantics]: '$1' returns the reference '$2', which is not modeled: a reference result is an alias of storage that must outlive the call (SPEC.md CONTRACTCOMP-012, EDGECASE-005)"
}

if "$CPPL" -std=c++20 -c "$2/negative/returned_reference.cpp" -o "$run/returned.o" > "$run/returned.log" 2>&1; then
    fail 'invalid returned reference accepted'
fi
test ! -e "$run/returned.o"
grep -Fq "error [kernel-rejection]: return path 'stale path 1' does not satisfy its contract" "$run/returned.log"
grep -Fq "error [kernel-rejection]: call-site precondition for 'missed -> checked' is not proven" "$run/returned.log"
for name in temporary converted uninitialized retained; do
    grep -F "error [unsupported-semantics]: verified function '$name'" "$run/returned.log" |
        grep -Fq "reference 'r' must bind a tracked local object"
done
for name in expires local converted_return materialized unrelated mismatched; do
    grep -Fq "error [$(alias_of "$name" 'const unsigned int &')" "$run/returned.log"
done

begin results

# SPEC: CONTRACTCOMP-012, EDGECASE-005
# A reference result, to caller storage, to a local and to a temporary.
case_of alias 'alias(' "$(alias_of alias 'int &')" <<'CPP'
verified int& alias(int& a)
    ensures (result == a)
{
    return a;
}

CPP
case_of dangling 'dangling(' "$(alias_of dangling 'const int &')" <<'CPP'
verified const int& dangling(int a)
    ensures (result == a)
{
    int b = a;
    return b;
}

CPP
case_of temporary 'temporary(' "$(alias_of temporary 'const int &')" <<'CPP'
verified const int& temporary(int a)
    expects (a < 100)
    ensures (result == a + 1)
{
    return a + 1;
}

CPP

# SPEC: CONTRACTCOMP-013
# A pointer result the contract says is not null grants no capability over
# its pointee: it can be neither handed on as readable nor read.
case_of handed 'pick(p)' "unsupported-semantics]: verified function 'handed' cannot be stated to the formal core: calling 'consume' requires 'readable' of the pointer passed for 'q', and only a pointer parameter of 'handed' whose contract states that capability can supply it" <<'CPP'
verified int* pick(int* a)
    expects (a != nullptr)
    ensures (result != nullptr)
{
    return a;
}

verified int consume(int* q)
    expects (readable(q))
    ensures (true)
{
    return *q;
}

verified int handed(int* p)
    expects (readable(p))
    ensures (true)
{
    return consume(pick(p));
}

CPP
case_of read 'read(' "unsupported-semantics]: verified function 'read' has a body this implementation cannot state as a value: dereferencing this expression requires a pointer whose storage this implementation can identify" <<'CPP'
verified int read(int* p)
    expects (readable(p))
    ensures (true)
{
    return *pick(p);
}

CPP
check

# SPEC: EDGECASE-004
# A temporary bound to a local reference is the value computed: a contract
# claiming more of it, or claiming that a write to it reached the operand it
# was computed from, is not proven.
begin extended
case_of claimed_more 'r;' "kernel-rejection]: return path 'claimed_more path 1' does not satisfy its contract" <<'CPP'
verified int claimed_more(int x)
    expects (x < 100 && x > -100)
    ensures (result == x + x + 1)
{
    const int& r = x + x;
    return r;
}

CPP
case_of write_reached 'x;' "kernel-rejection]: return path 'write_reached path 1' does not satisfy its contract" <<'CPP'
verified int write_reached(int x)
    ensures (result == 5)
{
    int&& r = x + 0;
    r = 5;
    return x;
}

CPP
check
