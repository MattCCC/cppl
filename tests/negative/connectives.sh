#!/usr/bin/env bash
# SPEC: FORALL-002 FORALL-003 SCHEMA-005
# The canonical connectives in both grammars, under every supported standard:
# `&&` over `||` over `==>` over `<==>`, `==>` to the right, `<==>` refused
# without parentheses, a loose C++ operator refused in a connective's operand,
# each at its exact token, and pointer member access next to `==>` kept C++.
set -euo pipefail
cppl=$1
mkdir -p "$3"
work=$(mktemp -d "$3/connectives.XXXXXXXX")

# reject POSITION REASON: every standard refuses the unit on stdin with REASON
# at line:column POSITION and writes no object.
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
        grep -F "unit.cpp:$position: error [" "$dir/log" | grep -Fq -- "$reason" || {
            cat "$dir/log" >&2
            exit 1
        }
        test ! -e "$dir/$standard.o"
    done
}

# accept: every standard verifies the unit on stdin.
accept() {
    local dir
    dir=$(mktemp -d "$work/case.XXXXXXXX")
    cat > "$dir/unit.cpp"
    for standard in c++17 c++20 c++23; do
        "$cppl" "-std=$standard" -c "$dir/unit.cpp" -o "$dir/$standard.o" \
            --cppl-emit-evidence="$dir/$standard.ev" > "$dir/log" 2>&1 || {
            cat "$dir/unit.cpp" "$dir/log" >&2
            exit 1
        }
        test -s "$dir/$standard.o"
    done
}

# FORALL-003: a chain of equivalences, in a C++ clause and in a mathematical
# Law, refused at its second `<==>`.
reject 3:22 "'<==>' does not associate: parenthesize one side of the chain" <<'CPP'
law chain(bool a, bool b, bool c)
    expects (a && b && c)
    proves (a <==> b <==> c);
CPP
reject 3:22 "'<==>' does not associate: parenthesize one side of the chain" <<'CPP'
law chain(@Prop a, @Prop b, @Prop c)
    expects (a, b, c)
    proves (a <==> b <==> c);
CPP
reject 2:44 "'<==>' does not associate: parenthesize one side of the chain" <<'CPP'
law body(bool a)
    proves (forall (int x) { x == x <==> a <==> a });
CPP

# GRAMMAR 33: the conditional operator and the assignments bind more loosely
# than `||` in C++, so an operand of a connective holding one needs parentheses.
reject 3:21 "'?' stands in an operand of '==>'" <<'CPP'
law conditional(bool p, int x, int y)
    expects (p)
    proves (p ==> p ? x == x : y == y);
CPP
reject 2:15 "'=' stands in an operand of '==>'" <<'CPP'
law assigned(int x, bool p)
    proves (x = 1 ==> p);
CPP

# The written grouping verifies, and so does the order of the connectives.
accept <<'CPP'
law left(bool a, bool b, bool c)
    expects (a && b && c)
    proves ((a <==> b) <==> c);

law right(bool a, bool b, bool c)
    expects (a && b && c)
    proves (a <==> (b <==> c));

law grouped(bool p, int x, int y)
    expects (p)
    proves (p ==> (p ? x == x : y == y));

law ordered(bool a, bool b, bool c)
    expects (c)
    proves (a && b || c ==> c <==> true);

law chained(bool a, bool b, bool c)
    expects (a ==> b ==> c)
    proves (b ==> a ==> c);

law grouped_math(@Prop a, @Prop b, @Prop c)
    expects (a, b, c)
    proves ((a <==> b) <==> c);
CPP

# FORALL-002, FORALL-003: `==>` and `<==>` are the only connectives. In a
# clause `->` is C++ member access, which Clang refuses between two Booleans,
# and `<->` is `<` before a member access with no left operand.
reject 2:19 "member reference type 'bool' is not a pointer" <<'CPP'
verified bool imp(bool a, bool b)
    expects (a -> b)
{
    return a;
}
CPP
reject 3:16 "expected expression" <<'CPP'
law iff(bool a, bool b)
    expects (a && b)
    proves (a <-> b);
CPP
reject 2:32 "member reference type 'bool' is not a pointer" <<'CPP'
law mixed(bool a, bool b)
    proves ((a ==> b) || (a -> b));
CPP

# A mathematical unit has neither token: `-` meets a `>` where an operand
# must start (unit_math_parser_test checks the offsets).
reject_math() {
    local reason=$1
    local dir
    dir=$(mktemp -d "$work/case.XXXXXXXX")
    cat > "$dir/unit.cpp"
    for standard in c++17 c++20 c++23; do
        if "$cppl" "-std=$standard" -c "$dir/unit.cpp" -o "$dir/$standard.o" > "$dir/log" 2>&1; then
            cat "$dir/unit.cpp" >&2
            echo "accepted under $standard" >&2
            exit 1
        fi
        grep -F "error [cppl-syntax]" "$dir/log" | grep -Fq -- "$reason" || {
            cat "$dir/log" >&2
            exit 1
        }
        test ! -e "$dir/$standard.o"
    done
}
reject_math "mathematical declaration 'imp': expected name before '>'" <<'CPP'
law imp(@Prop P, @Prop Q)
    expects (P)
    proves (P -> Q);
CPP
reject_math "mathematical declaration 'iff': expected name before '>'" <<'CPP'
law iff(@Prop P, @Prop Q)
    expects (P <-> Q)
    proves (P ==> Q);
CPP

# Pointer member access stays C++ on both sides of `==>` and verifies.
accept <<'CPP'
struct Gauge {
    int level;

    verified int read() const
        expects (this->level >= 0 ==> this->level < 100)
        ensures (result == this->level)
    {
        return this->level;
    }
};

int main() { return 0; }
CPP

# `->` next to the canonical connectives is C++ member access, which Clang
# resolves and refuses by its own rules.
reject 5:34 "no member named 'missing' in 'Node'" <<'CPP'
struct Node {
    int ready;
};
verified bool known(const Node* p)
    expects (p != nullptr ==> p->missing)
    ensures (result == (p != nullptr))
{
    return p != nullptr;
}
CPP

# SCHEMA-005: the premises of several `expects` clauses form one list.
accept <<'CPP'
law twice(@N x, @N y)
    expects (a : x == y)
    expects (b : y == @N(3))
    proves (x == @N(3));
CPP
reject 3:25 "use one 'proves' clause" <<'CPP'
law twice(@N x)
    expects (a : x == @N(3))
    proves (x == @N(3)) proves (x == @N(3));
CPP
