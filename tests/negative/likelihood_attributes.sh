#!/usr/bin/env bash
# SPEC: DECLCOVER-021, STMT-003
# Statements and labels marked `[[likely]]` or `[[unlikely]]` that must be refused.
#
# Each false claim is a twin of a function `fixtures/likelihood_attributes.cpp`
# proves, with a contract that would hold only if a marked branch, statement,
# loop body or label were skipped or taken alone. A statement attribute this
# implementation does not model is refused by the attribute it names.
set -euo pipefail
CPPL="$1"
WORK="$3"
mkdir -p "$WORK"
run=$(mktemp -d "$WORK/likelihood-negative.XXXXXX")

# refused <name> <diagnostic> [standard]: the program read from stdin is
# refused, writes no executable, and says why with the diagnostic named (an
# extended regular expression).
refused() {
    local name="$1" diagnostic="$2" standard="${3:-c++20}"
    cat > "$run/$name.cpp"
    if "$CPPL" "-std=$standard" "$run/$name.cpp" -o "$run/$name" > "$run/$name.log" 2>&1; then
        echo "$name was accepted" >&2
        cat "$run/$name.log" >&2
        exit 1
    fi
    if [ -e "$run/$name" ]; then
        echo "$name was refused, but wrote an executable" >&2
        exit 1
    fi
    if ! grep -Eq -- "$diagnostic" "$run/$name.log"; then
        echo "$name was refused, but not with: $diagnostic" >&2
        cat "$run/$name.log" >&2
        exit 1
    fi
}

false_claim='does not satisfy its contract|is not preserved by an iteration|does not hold on entry'

# The unlikely branch runs when the condition is false.
refused unlikely_branch_taken "$false_claim" <<'CPP'
verified unsigned probe(unsigned x)
    expects (x < 100u)
    ensures (result > 10u)
{
    if (x > 10u) [[likely]] {
        return x;
    } else [[unlikely]] {
        return x + 1u;
    }
}
int main() { return 0; }
CPP

# A marked statement runs.
refused marked_statement_runs "$false_claim" <<'CPP'
verified unsigned probe(unsigned x)
    expects (x < 100u)
    ensures (result == x)
{
    unsigned y = x;
    [[unlikely]] y = y + 1u;
    return y;
}
int main() { return 0; }
CPP

# A marked loop body runs on every iteration.
refused marked_loop_body_runs "$false_claim" <<'CPP'
verified unsigned probe(unsigned n)
    expects (n < 100u && n > 0u)
    ensures (result == 0u)
{
    unsigned i = 0u;
    while (i < n)
        invariant (i <= n)
        decreases (n - i)
    {
        [[likely]] i = i + 1u;
    }
    return i;
}
int main() { return 0; }
CPP

# Execution falls through a marked label into the next one.
refused marked_label_falls_through "$false_claim" <<'CPP'
verified unsigned probe(unsigned k)
    ensures (result == 1u || k != 0u)
{
    unsigned total = 0u;
    switch (k) {
    [[likely]] case 0u:
        total = total + 1u;
        [[fallthrough]];
    [[unlikely]] case 1u:
        total = total + 2u;
        break;
    [[unlikely]] default:
        total = 7u;
    }
    return total;
}
int main() { return 0; }
CPP

# A marked default label is where every other value goes.
refused marked_default_taken "$false_claim" <<'CPP'
verified unsigned probe(unsigned k)
    ensures (result != 7u)
{
    switch (k) {
    [[likely]] case 0u:
        return 1u;
    [[unlikely]] default:
        return 7u;
    }
}
int main() { return 0; }
CPP

# An assumption is not a likelihood: it is refused by name.
refused assumption_named "found a statement with the attribute '\[\[assume\(x>0u\)\]\]'" c++23 <<'CPP'
verified unsigned probe(unsigned x)
    ensures (result == x)
{
    [[assume(x > 0u)]];
    return x;
}
int main() { return 0; }
CPP

# Two marks are read only when each is exactly a likelihood.
refused mark_then_assumption "found a statement with the attribute" c++23 <<'CPP'
verified unsigned probe(unsigned x)
    ensures (result == x)
{
    [[likely]] [[assume(x > 0u)]];
    return x;
}
int main() { return 0; }
CPP

echo 'every false claim through a marked statement or label is refused, and each other attribute by name'
