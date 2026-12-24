#!/usr/bin/env bash
# SPEC: FORALL-002 FORALL-003
# The spellings `->` and `<->` are no connectives, and nothing names them: in
# a mathematical unit neither is a token of the fragment, and in a clause
# `->` is C++ member access, which Clang resolves by its own rules. Each unit
# is refused with exactly one error, at the exact token (Clang places a
# member-access refusal at the member name), under every supported standard,
# with no object and no evidence written, and pointer member access beside
# `==>` in the same unit is no error.
set -euo pipefail
cppl=$1
mkdir -p "$3"
work=$(mktemp -d "$3/obsolete-connectives.XXXXXXXX")

# reject POSITION REASON: every standard refuses the unit on stdin with one
# error, REASON at line:column POSITION, and writes no object or evidence.
reject() {
    local position=$1 reason=$2
    local dir
    dir=$(mktemp -d "$work/case.XXXXXXXX")
    cat > "$dir/unit.cpp"
    for standard in c++17 c++20 c++23; do
        if "$cppl" "-std=$standard" -c "$dir/unit.cpp" -o "$dir/$standard.o" \
            --cppl-emit-evidence="$dir/$standard.ev" > "$dir/log" 2>&1; then
            cat "$dir/unit.cpp" >&2
            echo "accepted under $standard" >&2
            exit 1
        fi
        grep -F "unit.cpp:$position: error [" "$dir/log" | { grep -Fq -- "$reason" && cat > /dev/null; } || {
            cat "$dir/log" >&2
            exit 1
        }
        if [ "$(grep -c ': error \[' "$dir/log")" -ne 1 ]; then
            echo "expected exactly one error under $standard" >&2
            cat "$dir/log" >&2
            exit 1
        fi
        if grep -Eqi 'legacy|migrat|deprecat|==>.* instead|write .==>' "$dir/log"; then
            echo "an old spelling got a message of its own under $standard" >&2
            cat "$dir/log" >&2
            exit 1
        fi
        test ! -e "$dir/$standard.o"
        test ! -s "$dir/$standard.ev"
    done
}

# A mathematical Law scans `->` as `-` and `>`: an operand must start where
# the `>` stands, and the error is at that column, inside the C++ token.
reject 1:30 "mathematical declaration 'imply': expected name before '>'" <<'CPP'
law imply(@Prop P) proves(P -> P);
CPP
reject 1:39 "mathematical declaration 'same': expected name before '>'" <<'CPP'
law same(@Prop P, @Prop Q) proves(P <-> Q);
CPP
reject 3:16 "mathematical declaration 'nested': expected name before '>'" <<'CPP'
law nested(@Prop P, @Prop Q)
    expects (P)
    proves (Q -> (P ==> P));
CPP

# `->` between two Booleans is member access on a `bool`, refused at `b`.
reject 2:19 "member reference type 'bool' is not a pointer" <<'CPP'
verified bool implies(bool a, bool b)
    ensures (a -> b)
{
    return !a || b;
}
CPP

# `<->` is `<` before a member access with no left operand.
reject 2:22 "expected expression" <<'CPP'
verified bool same(bool a, bool b)
    ensures (result <-> (a == b))
{
    return a == b;
}
CPP

# Parentheses change nothing: `(a -> b)` is member access too.
reject 2:21 "member reference type 'bool' is not a pointer" <<'CPP'
verified bool either(bool a, bool b)
    ensures ((a) -> b || result)
{
    return true;
}
CPP

# Pointer member access beside `==>` is ordinary C++; the old arrow in the
# same unit is the one error.
reject 11:19 "member reference type 'bool' is not a pointer" <<'CPP'
struct Cell {
    bool ready;
};
verified bool ready_of(const Cell* p)
    expects (p != nullptr ==> p->ready)
    ensures (p != nullptr ==> result == p->ready)
{
    return p != nullptr && p->ready;
}
verified bool implies(bool a, bool b)
    ensures (a -> b)
{
    return !a || b;
}
CPP

# In a Law, under `!` and beside a canonical connective, the error is still
# Clang's, at the member name.
reject 2:25 "member reference type 'bool' is not a pointer" <<'CPP'
law wrong(bool a, bool b)
    proves (!(a == b -> a) && (b ==> a));
CPP
