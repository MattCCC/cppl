#!/usr/bin/env bash
# SPEC: ARITH-019
# `__builtin_expect(e, c)` is the value of `e`: a branch on it, a value
# returned from it and a contract reading it verify, its operand owes what it
# owes anywhere, every integer constant expression is an expectation, and one
# that is not a constant is refused. The refused half is
# `negative/builtin_expect.sh`.
set -euo pipefail
CPPL="$1"
FIXTURES="$2"
WORK="$3"
RECHECK="$5"
mkdir -p "$WORK"
run=$(mktemp -d "$WORK/builtin-expect.XXXXXX")

cat > "$run/tested.cpp" <<'CPP'
verified int sign(int x)
    ensures (result == (x > 0 ? 1 : 0))
{
    if (__builtin_expect(x > 0, 1)) {
        return 1;
    }
    return 0;
}

verified long same(int x)
    ensures (result == x)
{
    return __builtin_expect(x, 0);
}

verified int rarely(int x)
    expects (x < 1000)
    ensures (result == x + 1)
{
    if (__builtin_expect(x == 7, 0)) {
        return 8;
    }
    return x + 1;
}

int main() {
    return sign(5) == 1 && sign(-5) == 0 && same(-3) == -3 && rarely(7) == 8 && rarely(1) == 2 ? 0 : 1;
}
CPP

for standard in c++17 c++20 c++23; do
    if ! "$CPPL" "-std=$standard" "$run/tested.cpp" -o "$run/tested-$standard" \
        "--cppl-emit-evidence=$run/tested-$standard.ev" > "$run/tested-$standard.log" 2>&1; then
        echo "tested.cpp was refused ($standard)" >&2
        cat "$run/tested-$standard.log" >&2
        exit 1
    fi
    "$RECHECK" "$run/tested-$standard.ev" > "$run/tested-$standard.recheck"
    grep -Eq ' 0 trusted, 0 rejected of [1-9][0-9]* obligations' "$run/tested-$standard.recheck"
    "$run/tested-$standard"
done

# Every integer constant expression is an expectation, and a condition under a
# hint says what it says without one: `likely(!b)` compares a converted `!b`
# with 0, which is the value of `b`.
for name in builtin_expect_constants converted_negations; do
    for standard in c++17 c++20 c++23 c++26; do
        output="$run/$name-$standard"
        if ! "$CPPL" "-std=$standard" "$FIXTURES/$name.cpp" -o "$output" "--cppl-emit-evidence=$output.ev" \
            > "$output.log" 2>&1; then
            echo "$name.cpp was refused ($standard)" >&2
            cat "$output.log" >&2
            exit 1
        fi
        "$RECHECK" "$output.ev" > "$output.recheck"
        grep -Eq '^cppl-recheck: ([1-9][0-9]*) proven assumption-free, .* 0 trusted, 0 rejected of \1 obligations' \
            "$output.recheck"
        "$output"
    done
done

if "$CPPL" -std=c++20 "$FIXTURES/negative/converted_negations.cpp" -o "$run/negations" > "$run/negations.log" 2>&1; then
    echo "a contract that states the opposite of its condition was accepted" >&2
    exit 1
fi
test ! -e "$run/negations"
for function in 7:5-hinted 16:5-hinted_against 25:5-hinted_conjunction 34:5-converted 43:5-compared 53:5-supposed; do
    if ! grep -qF "converted_negations.cpp:${function%%-*}: error [proof-failure]: verified function '${function#*-}' does not satisfy its contract" \
        "$run/negations.log"; then
        echo "${function#*-} was not refused for its contract" >&2
        cat "$run/negations.log" >&2
        exit 1
    fi
done

refuse() {
    local name="$1"
    shift
    cat > "$run/$name.cpp"
    if "$CPPL" -std=c++20 "$run/$name.cpp" -o "$run/$name" > "$run/$name.log" 2>&1; then
        echo "$name was accepted" >&2
        exit 1
    fi
    test ! -e "$run/$name"
    for expected in "$@"; do
        if ! grep -Eq -- "$expected" "$run/$name.log"; then
            echo "$name was not refused for the reason it fails: $expected" >&2
            cat "$run/$name.log" >&2
            exit 1
        fi
    done
}

# The value is `e`, never the expectation `c`.
refuse expected_is_hint "verified function 'always' does not satisfy its contract" <<'CPP'
verified long always(int x)
    ensures (result == 1)
{
    return __builtin_expect(x, 1);
}

int main() { return always(1) == 1 ? 0 : 1; }
CPP

# The operand owes its definedness as it does anywhere.
refuse operand_defined "is not shown to have defined behavior" <<'CPP'
verified long ratio(int x, int y)
    ensures (true)
{
    return __builtin_expect(x / y, 1);
}

int main() { return ratio(4, 2) == 2 ? 0 : 1; }
CPP

# An expectation Clang cannot compute could have an effect: not modeled.
refuse expectation_not_constant "'__builtin_expect'" <<'CPP'
verified int sign(int x, int hint)
    ensures (result == (x > 0 ? 1 : 0))
{
    if (__builtin_expect(x > 0, hint)) {
        return 1;
    }
    return 0;
}

int main() { return sign(5, 1) == 1 ? 0 : 1; }
CPP

echo 'a call of __builtin_expect is the value of its first operand'
