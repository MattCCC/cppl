#!/usr/bin/env bash
# SPEC: DEFINEDBEHAVIOR-026, EDGECASE-034, EXCEPTCONCUR-002, INTERACT-007, INTERACT-008, COVERAGE-043
#
# A verified function declared not to throw (SPEC.md 33, T.26, Annex Z.34). An
# exception reaching its end ends the program through std::terminate; a path
# that throws owes no postcondition, which would make termination look like
# an exit with nothing owed. So a `throw` in such a body, reached or not, a
# call of anything neither verified nor declared not to throw, and a call of a
# verified function whose body may end by an exception, are refused by name: a
# normal postcondition does not show exception freedom. A body that only calls
# functions shown or declared not to throw, loops and asks `noexcept(...)` is
# verified and runs as C++ runs it.
set -euo pipefail

CPPL="$1"
WORK="$3"

mkdir -p "$WORK"
run=$(mktemp -d "$WORK/noexcept-bodies.XXXXXX")
unit="$run/bodies.cpp"

fail() {
    echo "$1" >&2
    exit 1
}

cat > "$unit" <<'CPP'
#include <stdexcept>
#include <vector>

verified int throwing(int x)
    ensures (result == x)
{
    if (x < 0) {
        throw 1;
    }
    return x;
}
CPP

# refused <name> <use> <reason> [end]: the verified function <name> follows on
# stdin. It is refused for <reason>, whose `@` is the number of the first of
# its lines that holds <use>, ending as a refusal read from the body alone does
# unless <end> is given.
expected=()
refused() {
    local name="$1" use="$2" reason="$3" first line column
    local end="${4:-, and '$name' is declared not to throw: an exception reaching its end would end the program through std::terminate, which is not an exit any path models (SPEC.md DEFINEDBEHAVIOR-026, EXCEPTCONCUR-002)}"
    first=$(($(wc -l < "$unit") + 1))
    cat >> "$unit"
    line=$(awk -v from="$first" -v name=" $name(" 'NR >= from && index($0, name) { print NR; exit }' "$unit")
    column=$(awk -v at="$line" -v name=" $name(" 'NR == at { print index($0, name) + 1 }' "$unit")
    use=$(awk -v from="$first" -v use="$use" 'NR >= from && index($0, use) { print NR; exit }' "$unit")
    expected+=("bodies.cpp:$line:$column: error [unsupported-semantics]: verified function '$name' has a body this implementation cannot state as a value: ${reason//@/$use}$end")
}

# A throw, whether its path is taken or not and whatever it throws, and in
# whichever spelling of the specification.
refused thrown 'throw 1;' "it throws at line @" <<'CPP'
verified int thrown(int x) noexcept
    ensures (result >= 0)
{
    if (x < 0) {
        throw 1;
    }
    return x;
}

CPP
refused never_thrown 'throw 1;' "it throws at line @" <<'CPP'
verified int never_thrown(int x) noexcept
    ensures (result == x)
{
    if (x != x) {
        throw 1;
    }
    return x;
}

CPP
refused thrown_standard 'throw std::invalid_argument' "it throws at line @" <<'CPP'
verified int thrown_standard(int x) noexcept(true)
    ensures (result >= 0)
{
    if (x < 0) {
        throw std::invalid_argument("negative");
    }
    return x;
}

CPP

# What a verified callee not shown to return normally would do.
unshown=" in a function declared not to throw, and that call is not shown not to end by an exception, which would end the program through std::terminate, not an exit any path models (SPEC.md DEFINEDBEHAVIOR-026, EXCEPTCONCUR-002)"

# A call of a function that may throw: a verified one whose path throws, and a
# library operation that may fail to allocate.
refused calls_throwing 'return throwing(x);' "it calls 'throwing' at line @" "$unshown" <<'CPP'
verified int calls_throwing(int x) noexcept
    ensures (result == x)
{
    return throwing(x);
}

CPP
refused allocates 'v.push_back(x);' "it calls 'push_back' at line @, which is not declared not to throw" <<'CPP'
verified unsigned long allocates(unsigned x) noexcept
    ensures (true)
{
    std::vector<unsigned> v;
    v.push_back(x);
    return v.size();
}

CPP

# A handler that names a type catches only that type, and one that catches
# everything may throw again.
refused caught_by_type 'return throwing(x);' "it calls 'throwing' at line @" "$unshown" <<'CPP'
verified int caught_by_type(int x) noexcept
    ensures (true)
{
    try {
        return throwing(x);
    } catch (int) {
        return 0;
    }
}

CPP
refused thrown_again 'throw;' "it throws at line @" <<'CPP'
verified int thrown_again(int x) noexcept
    ensures (true)
{
    try {
        return throwing(x);
    } catch (...) {
        throw;
    }
}

CPP

echo 'int main() { return 0; }' >> "$unit"
log="$run/bodies.log"
status=0
(cd "$run" && "$CPPL" -std=c++20 -c bodies.cpp -o bodies.o) > "$log" 2>&1 || status=$?
# A refusal is an ordinary failure; a crash or a missing tool is not one.
[ "$status" -eq 1 ] || { cat "$log" >&2; fail "the unit ended with status $status, not a refusal"; }
[ ! -e "$run/bodies.o" ] || fail "an object was written for the unit"
if grep -qE 'PROVEN|C\+\+L Trust Report' "$log"; then
    cat "$log" >&2
    fail "the unit was described as proven"
fi
for diagnostic in "${expected[@]}"; do
    grep -qxF -- "$diagnostic" "$log" || { cat "$log" >&2; fail "not refused for the stated reason: $diagnostic"; }
done
errors=$(grep -c 'error \[' "$log")
[ "$errors" -eq "${#expected[@]}" ] || { cat "$log" >&2; fail "$errors errors for ${#expected[@]} refused cases"; }

# What a function declared not to throw may do: loop, ask `noexcept(...)`,
# call what is declared not to throw or a verified function whose body shows
# it, and throw or call what may where a `catch (...)` catches it; so may a
# destructor (CLASS-005).
cat > "$run/kept.cpp" <<'CPP'
verified unsigned same(unsigned x) noexcept
    ensures (result == x)
{
    return x;
}

verified unsigned plain(unsigned x)
    ensures (result == x)
{
    return x;
}

verified unsigned calls_plain(unsigned x) noexcept
    ensures (result == x)
{
    return plain(x);
}

verified unsigned counted(unsigned n) noexcept
    expects (n < 1000u)
    ensures (result == n)
{
    unsigned i = 0u;
    while (i < n)
        invariant (i <= n)
        decreases (n - i)
    {
        i = i + 1u;
    }
    if (noexcept(same(i))) {
        return same(i);
    }
    return i;
}

verified unsigned checked(unsigned x)
    ensures (result == x && x <= 8u)
{
    if (x > 8u) {
        throw 1;
    }
    return x;
}

verified unsigned small(unsigned x) noexcept
    ensures (result <= 8u)
{
    try {
        if (x == 3u) {
            throw x;
        }
        return checked(x);
    } catch (...) {
        return 0u;
    }
}

struct Settling {
    unsigned held;

    verified ~Settling()
        ensures (true)
    {
        try {
            held = checked(held);
        } catch (...) {
            held = 0u;
        }
    }
};

verified unsigned settled(unsigned x)
    ensures (result == x)
{
    Settling settling{x};
    return x;
}

int main() {
    return counted(3u) == 3u && calls_plain(4u) == 4u && small(9u) == 0u && small(3u) == 0u && small(7u) == 7u && settled(9u) == 9u ? 0 : 1;
}
CPP
(cd "$run" && "$CPPL" -std=c++20 kept.cpp -o kept --cppl-trust-report) > "$run/kept.log" 2>&1 ||
    { cat "$run/kept.log" >&2; fail "kept was refused"; }
grep -Eq "^Function contracts proven: +8$" "$run/kept.log" || { cat "$run/kept.log" >&2; fail "kept is not proven"; }
"$run/kept" || fail "kept did not run to what its contract states"

echo "${#expected[@]} ways an exception could reach a function declared not to throw were refused, and the rest kept"
