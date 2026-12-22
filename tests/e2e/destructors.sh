#!/usr/bin/env bash
# SPEC: CONTRACT-012, CLASS-005, COVERAGE-056, STMT-008, DEFINEDBEHAVIOR-010
# SPEC: CONSTRUCT-141, VERIFIED-029
#
# Verified destructors (`fixtures/destructors.cpp`): each is verified against
# its contract, and each local of its class is destroyed where its lifetime
# ends, at the end of its block and at each return, break, continue and goto
# that leaves it, the latest declared first. Each destruction owes the
# destructor's precondition. In every supported standard each contract and each
# such precondition is proven with nothing unresolved, the program runs as
# written, and the runtime program CPPL hands to Clang is the source with the
# contracts blanked: each destructor keeps its body, in the class or out of
# line, and the program compiles as ordinary C++ on its own. The refused halves
# are in `negative/destructors.sh`.
set -euo pipefail
CPPL="$1"
FIXTURES="$2"
WORK="$3"
CLANG="$4"
mkdir -p "$WORK"
run=$(mktemp -d "$WORK/destructors.XXXXXX")

expected=$'4 5 3 7 9\n8 3 1 6\n2 3 4'

# The guard is still held when the condition is tested. Only the two
# arms release it. A continue in the loop retains the initializer.
cat > "$run/scopes.cpp" <<'CPP'
struct Lock {
    unsigned held;
    verified ~Lock() expects (held == 0u) {}
};

// SPEC: MEM-004, MEM-006
verified unsigned release_alias()
    ensures (result == 0u)
{
    Lock lock{1u};
    {
        Lock& alias = static_cast<Lock&>(lock);
        alias.held = 0u;
    }
    return lock.held;
}

verified unsigned choose(bool take)
    ensures (result == 0u)
{
    if (Lock lock{1u}; take) {
        lock.held = 0u;
        return lock.held;
    } else {
        unsigned& alias = lock.held;
        alias = 0u;
    }
    return 0u;
}

verified unsigned stop(unsigned n)
    ensures (result <= n)
{
    unsigned i = 0u;
    for (Lock lock{0u}; i < n; ++i)
        invariant (i <= n)
        decreases (n - i)
    {
        if (i == 1u) continue;
        if (i == 2u) break;
    }
    return i;
}

int main() {
    return release_alias() || choose(true) || choose(false) || stop(0u) != 0u || stop(3u) != 2u;
}
CPP

for standard in c++17 c++20 c++23 c++26; do
    "$CPPL" "-std=$standard" "$run/scopes.cpp" -o "$run/guards" \
        --cppl-trust-report "--cppl-emit-projection=$run/guards.cpp" > "$run/guards.log"
    grep -Eq '^Unresolved obligations: +0$' "$run/guards.log"
    "$run/guards"
    "$CLANG" "-std=$standard" -x c++-cpp-output "$run/guards.cpp" -o "$run/guards-erased"
    "$run/guards-erased"
    "$CPPL" "-std=$standard" "$FIXTURES/destructors.cpp" -o "$run/program" \
        --cppl-trust-report "--cppl-emit-projection=$run/runtime.cpp" > "$run/report"
    for line in 'Function contracts proven: +19' '  partial correctness only: +0' 'Call preconditions proven: +33' \
        'Loop invariants proven: +10' 'Loop measures proven: +4' 'Unresolved obligations: +0' \
        'Trusted external axioms: +0' 'Unsafe regions: +0'; do
        if ! grep -Eq "^$line\$" "$run/report"; then
            echo "destructors ($standard) does not report '$line'" >&2
            cat "$run/report" >&2
            exit 1
        fi
    done
    # Each destructor is a claim of its own, named by its class.
    for claim in Depth::~Depth Lock::~Lock Depth::Depth Depth::enter Depth::leave helper returned released \
        listed labelled nested looped stopped switched jumped \
        arrayed member Releasing::~Releasing releasing; do
        grep -q "contract of $claim (" "$run/report"
    done

    output=$("$run/program")
    if [ "$output" != "$expected" ]; then
        printf 'destructors (%s) printed\n%s\nexpected\n%s\n' "$standard" "$output" "$expected" >&2
        exit 1
    fi

    # The runtime program is ordinary C++: no probe reaches it, and each
    # destructor keeps its body, written where it was.
    if grep -q '__cppl_' "$run/runtime.cpp"; then
        echo "analysis scaffolding reached the runtime program ($standard)" >&2
        exit 1
    fi
    for kept in '^ +~Depth\(\)$' '^ +~Lock\(\)$' '^Lock::~Lock\(\) \{\}$'; do
        if ! grep -Eq "$kept" "$run/runtime.cpp"; then
            echo "the runtime program does not keep '$kept' ($standard)" >&2
            exit 1
        fi
    done
    if grep -Eq 'expects|ensures|[^[:alnum:]_]old\(' "$run/runtime.cpp"; then
        echo "a contract clause reached the runtime program ($standard)" >&2
        exit 1
    fi
    "$CLANG" "-std=$standard" -x c++-cpp-output "$run/runtime.cpp" -o "$run/erased"
    if [ "$("$run/erased")" != "$output" ]; then
        echo "the erased program behaves differently ($standard)" >&2
        exit 1
    fi
done
