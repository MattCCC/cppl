#!/usr/bin/env bash
# SPEC: CONTRACT-024 CONTRACT-009 CLASS-016 TUBOUND-002 TUBOUND-003
# Every reader of a contract sees each of its repeated clauses, and a clause a
# reader cannot establish is reported at that clause: entry values read by a
# second postcondition, a template instantiated with two preconditions, an
# override checked clause by clause against what it overrides, and a contract
# that crosses translation units through a verification interface. Each
# accepted program is proven with nothing unresolved, its evidence rechecks
# and it runs, in c++17, c++20 and c++23. Callers, bodies, declarations,
# constructors and erasure are in e2e/repeated_clauses.sh.
set -euo pipefail
CPPL="$1"
WORK="$3"
CLANG="$4"
RECHECK="$5"
mkdir -p "$WORK"
run=$(mktemp -d "$WORK/repeated-clause-readers.XXXXXX")
cd "$run"

fail() {
    echo "$1" >&2
    if [ -n "${2:-}" ]; then cat "$2" >&2; fi
    exit 1
}

# accept NAME: the unit on stdin is proven, rechecked and runs to exit 0.
accept() {
    local name=$1 std
    mkdir "$name"
    cat > "$name/unit.cpp"
    for std in c++17 c++20 c++23; do
        "$CPPL" "-std=$std" "$name/unit.cpp" -o "$name/program.$std" --cppl-emit-evidence="$name/evidence.$std" \
            --cppl-trust-report > "$name/report.$std" 2>&1 || fail "$name was refused in $std" "$name/report.$std"
        grep -Eq '^Unresolved obligations: +0$' "$name/report.$std" \
            || fail "$name: an obligation is unresolved in $std" "$name/report.$std"
        "$RECHECK" "$name/evidence.$std" > "$name/recheck.$std" 2>&1 \
            || fail "$name: the evidence did not recheck in $std" "$name/recheck.$std"
        grep -Eq ' 0 trusted, 0 rejected of [1-9][0-9]* obligations' "$name/recheck.$std" \
            || fail "$name: the recheck did not prove every obligation in $std" "$name/recheck.$std"
        "./$name/program.$std" || fail "$name did not run to exit 0 in $std"
    done
}

# reject NAME POSITION MESSAGE [NOTE]: in every standard the unit on stdin is
# refused with exactly one error, MESSAGE at line:column POSITION, with NOTE
# among its notes, and writes no object.
reject() {
    local name=$1 position=$2 message=$3 note=${4:-} std
    mkdir "$name"
    cat > "$name/unit.cpp"
    for std in c++17 c++20 c++23; do
        if "$CPPL" "-std=$std" -c "$name/unit.cpp" -o "$name/unit.$std.o" > "$name/log.$std" 2>&1; then
            fail "$name was accepted in $std"
        fi
        test ! -e "$name/unit.$std.o"
        [ "$(grep -c ': error \[' "$name/log.$std")" = 1 ] || fail "$name: not exactly one error in $std" "$name/log.$std"
        grep -F "unit.cpp:$position: error [" "$name/log.$std" | { grep -qF -- "$message" && cat > /dev/null; } \
            || fail "$name: expected '$message' at $position in $std" "$name/log.$std"
        if [ -n "$note" ]; then
            grep -F "unit.cpp:$position: note: " "$name/log.$std" | { grep -qF -- "$note" && cat > /dev/null; } \
                || fail "$name: expected the note '$note' in $std" "$name/log.$std"
        fi
    done
}

# Entry values: the caller is given the second postcondition, which reads
# `old(x)`, and owes the second precondition at its own clause.
accept entry_values <<'CPP'
verified void bump(int& x)
    expects (x >= 0)
    expects (x < 1000)
    ensures (x > old(x))
    ensures (x == old(x) + 1)
{
    x = x + 1;
}

verified int twice(int start)
    expects (start >= 0)
    expects (start < 10)
    ensures (result == start + 2)
{
    int value = start;
    bump(value);
    bump(value);
    return value;
}

int main() {
    return twice(3) - 5;
}
CPP
reject entry_values_second_precondition 15:5 "call-site precondition for 'twice -> bump' is not proven" \
    "the precondition owed here is the clause written at entry_values_second_precondition/unit.cpp:3:5" <<'CPP'
verified void bump(int& x)
    expects (x >= 0)
    expects (x < 1000)
    ensures (x > old(x))
    ensures (x == old(x) + 1)
{
    x = x + 1;
}

verified int twice(int start)
    expects (start >= 0)
    ensures (result == start + 1)
{
    int value = start;
    bump(value);
    return value;
}
CPP

# A template: each instantiation is given both postconditions and owes both
# preconditions, each at its own clause.
accept template_instance <<'CPP'
template <typename T>
verified T clamp_low(T value, T low)
    expects (low >= 0)
    expects (value >= 0)
    ensures (result >= low)
    ensures (result >= value)
{
    if (value < low) {
        return low;
    }
    return value;
}

verified int use(int a)
    expects (a >= 0)
    expects (a < 100)
    ensures (result >= 3)
    ensures (result >= a)
{
    return clamp_low(a, 3);
}

int main() {
    return use(5) - 5;
}
CPP
reject template_second_precondition 18:5 "call-site precondition for 'use -> raise' is not proven" \
    "the precondition owed here is the clause written at template_second_precondition/unit.cpp:4:5" <<'CPP'
template <typename T>
verified void raise(T& value, T low)
    expects (low >= 0)
    expects (value >= 0)
    ensures (value >= low)
    ensures (value >= old(value))
{
    if (value < low) {
        value = low;
    }
}

verified int use(int a)
    expects (a < 100)
    ensures (result == 0)
{
    int v = a;
    raise(v, 3);
    return 0;
}
CPP

# Overriding: an override may require less and guarantee more, clause by
# clause, and a call through the base is verified from all of the base's
# clauses.
accept override_substitutable <<'CPP'
namespace {
struct Gauge {
    virtual verified unsigned level(unsigned n) const
        expects (n > 0u)
        expects (n < 100u)
        ensures (result >= 1u)
        ensures (result <= n) = 0;
};

struct Exact final : Gauge {
    verified unsigned level(unsigned n) const override
        expects (n > 0u)
        ensures (result >= 1u)
        ensures (result <= n)
        ensures (result == n)
    {
        return n;
    }
};
} // namespace

verified unsigned through(const Gauge& gauge)
    ensures (result >= 1u)
    ensures (result <= 7u)
{
    return gauge.level(7u);
}

int main() {
    Exact exact;
    return static_cast<int>(through(exact)) - 7;
}
CPP

# An override that requires more is refused at the clause that requires it,
# wherever it stands among the override's preconditions.
override_base='namespace {
struct Gauge {
    virtual verified unsigned level(unsigned n) const
        expects (n > 0u)
        expects (n < 100u)
        ensures (result >= 1u)
        ensures (result <= n) = 0;
};'
stronger="override 'Picky::level' requires more than 'Gauge::level', which it overrides"
reject override_stronger_last 14:9 "$stronger" "to prove: n < 50" <<CPP
$override_base

struct Picky final : Gauge {
    verified unsigned level(unsigned n) const override
        expects (n > 0u)
        expects (n < 100u)
        expects (n < 50u)
        ensures (result >= 1u)
        ensures (result <= n)
    {
        return 1u;
    }
};
} // namespace
CPP
reject override_stronger_first 12:9 "$stronger" "to prove: n < 50" <<CPP
$override_base

struct Picky final : Gauge {
    verified unsigned level(unsigned n) const override
        expects (n < 50u)
        expects (n > 0u)
        ensures (result >= 1u)
        ensures (result <= n)
    {
        return 1u;
    }
};
} // namespace
CPP

# An override that guarantees less than the base's second postcondition is
# refused, and the clause it misses is what is owed.
reject override_weaker 13:9 "override 'Loose::level' does not guarantee the postcondition of 'Gauge::level'" \
    "to prove: result >= 1 && result <= n" <<CPP
$override_base

struct Loose final : Gauge {
    verified unsigned level(unsigned n) const override
        expects (n > 0u)
        ensures (result >= 1u)
    {
        return 1u;
    }
};
} // namespace
CPP

# Across translation units: the interface carries every clause. The client is
# given the second postcondition and owes the second precondition, reported
# at that clause of the header.
mkdir interface
cd interface
cat > span.hpp <<'CPP'
#pragma once

verified int narrow(int a)
    expects (a >= 0)
    expects (a < 1000)
    ensures (result >= 0)
    ensures (result <= a);
CPP
cat > library.cpp <<'CPP'
#include "span.hpp"

verified int narrow(int a)
    expects (a >= 0)
    expects (a < 1000)
    ensures (result >= 0)
    ensures (result <= a)
{
    return a / 2;
}
CPP
cat > client.cpp <<'CPP'
#include "span.hpp"

verified int use(int a)
    expects (a >= 0)
    expects (a < 10)
    ensures (result >= 0)
    ensures (result <= 9)
{
    return narrow(a);
}

int main() {
    return use(4) - 2;
}
CPP
cat > client_unguarded.cpp <<'CPP'
#include "span.hpp"

verified int use(int a)
    expects (a >= 0)
    ensures (result <= a)
{
    return narrow(a);
}
CPP
for std in c++17 c++20 c++23; do
    "$CPPL" "-std=$std" -c library.cpp -o "library.$std.o" "--cppl-emit-interface=library.$std.cppli" \
        > "library.$std.log" 2>&1 || fail "the library was refused in $std" "library.$std.log"
    "$CPPL" "-std=$std" -c client.cpp -o "client.$std.o" "--cppl-import-interface=library.$std.cppli" \
        --cppl-trust-report > "client.$std.log" 2>&1 || fail "the client was refused in $std" "client.$std.log"
    grep -Eq '^Unresolved obligations: +0$' "client.$std.log" \
        || fail "a client obligation is unresolved in $std" "client.$std.log"
    "$CLANG" "-std=$std" "library.$std.o" "client.$std.o" -o "program.$std"
    "./program.$std" || fail "the linked program did not run to exit 0 in $std"
    if "$CPPL" "-std=$std" -c client_unguarded.cpp -o "unguarded.$std.o" \
        "--cppl-import-interface=library.$std.cppli" > "unguarded.$std.log" 2>&1; then
        fail "the unguarded client was accepted in $std"
    fi
    [ "$(grep -c ': error \[' "unguarded.$std.log")" = 1 ] \
        || fail "the unguarded client has not exactly one error in $std" "unguarded.$std.log"
    grep -q "client_unguarded.cpp:7:12: error \[kernel-rejection\]: call-site precondition for 'use -> narrow'" \
        "unguarded.$std.log" || fail "the unguarded call is not refused at the call in $std" "unguarded.$std.log"
    grep -q "note: the precondition owed here is the clause written at .*span.hpp:5:5" "unguarded.$std.log" \
        || fail "the owed clause is not the header's second precondition in $std" "unguarded.$std.log"
done
