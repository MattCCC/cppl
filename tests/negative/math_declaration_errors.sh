#!/usr/bin/env bash
# SPEC: SCHEMA-018 SCHEMA-002 FORALL-003 COLLECTION-002
# The declarations of a mathematical unit are refused one at a time. A
# malformed declaration is one error at its own token, and the next
# declaration is still read, so independent defects are each reported once
# and nothing that reads a refused declaration is checked. A binder of a
# mathematical declaration never shadows a binding in scope, whatever binds
# it: a parameter, a premise name, a quantifier, a lambda, a match arm, a
# `let` or the arm of a proof statement; names are reused only in disjoint
# scopes. A concrete mathematical Law keeps the C++ rule instead. A
# collection literal has elements only after a sequence or set type.
set -euo pipefail
cppl=$1
mkdir -p "$3"
work=$(mktemp -d "$3/math-declaration-errors.XXXXXXXX")

# reject POSITION|REASON...: every standard refuses the unit on stdin with
# exactly the listed errors, each once at line:column POSITION and ending
# with REASON, and writes no object or evidence.
reject() {
    local dir expected position reason count line
    dir=$(mktemp -d "$work/case.XXXXXXXX")
    cat > "$dir/unit.cpp"
    for standard in c++17 c++20 c++23; do
        if "$cppl" "-std=$standard" -c "$dir/unit.cpp" -o "$dir/$standard.o" \
            --cppl-emit-evidence="$dir/$standard.ev" > "$dir/log" 2>&1; then
            cat "$dir/unit.cpp" >&2
            echo "accepted under $standard" >&2
            exit 1
        fi
        for expected in "$@"; do
            position=${expected%%|*}
            reason=${expected#*|}
            count=0
            while IFS= read -r line; do
                if [[ $line == *"unit.cpp:$position: error ["* && $line == *"$reason" ]]; then
                    count=$((count + 1))
                fi
            done < "$dir/log"
            if [ "$count" -ne 1 ]; then
                echo "expected '$reason' once at $position under $standard" >&2
                cat "$dir/log" >&2
                exit 1
            fi
        done
        if [ "$(grep -c ': error \[' "$dir/log")" -ne "$#" ]; then
            echo "expected exactly $# error(s) under $standard" >&2
            cat "$dir/log" >&2
            exit 1
        fi
        test ! -e "$dir/$standard.o"
        test ! -s "$dir/$standard.ev"
    done
}

# accept: every standard accepts the unit on stdin and writes its evidence.
accept() {
    local dir
    dir=$(mktemp -d "$work/case.XXXXXXXX")
    cat > "$dir/unit.cpp"
    for standard in c++17 c++20 c++23; do
        "$cppl" "-std=$standard" -fsyntax-only "$dir/unit.cpp" --cppl-emit-evidence="$dir/$standard.ev"
        test -s "$dir/$standard.ev"
    done
}

chain="'<==>' does not associate: parenthesize one side of the chain before '<==>' (SPEC.md FORALL-003)"
shadow() {
    echo "binder '$1' shadows a binding in scope (SPEC.md SCHEMA-018)"
}

# Two malformed Laws around a well-formed one: each is refused at its token.
reject "2:32|mathematical declaration 'first': $chain" \
    "8:24|mathematical declaration 'second': expected name before ')'" <<'CPP'
law first(@Type T, T x)
    proves (x == x <==> x == x <==> true);

law fine(@Type T, T x)
    proves (x == x);

law second(@Type T, T x)
    proves (x == x ==> );
CPP

# Three malformed declarations of three kinds, and a Law that reads one of
# them: nothing reports the Law that names the refused definition.
reject "1:38|mathematical declaration 'Count': expected ';' before '}'" \
    "3:29|mathematical declaration 'twice': expected name before ';'" \
    "5:38|mathematical declaration 'later': expected name before ')'" <<'CPP'
@inductive Count { Zero; Succ(Count) }
law fine(@Type T, T x) proves (x == x);
@def twice(@N n) : @N = n + ;
law reads(@N n) expects(h : twice(n) == twice(n)) proves (n == n);
law later(@Type T, T x) proves (x == );
CPP

# COLLECTION-002. An untyped literal and a map literal are empty, and a
# comma stands between two elements: each is refused at its own token.
reject "1:33|mathematical declaration 's': a collection literal without its type is empty; write @Seq<T>{a, b} or @Set<T>{a, b} (SPEC.md COLLECTION-002) before 'a'" <<'CPP'
law s(@Type T,T a) proves(size({a}) == @N(1));
CPP
reject "1:46|mathematical declaration 's': a map literal is empty; add entries with put(m, k, v) (SPEC.md COLLECTION-002) before 'k'" <<'CPP'
law s(@N k,@Z v) proves(contains(@Map<@N,@Z>{k},k));
CPP
reject "1:42|mathematical declaration 's': expected name before '}'" <<'CPP'
law s(@Type T,T a) proves(size(@Seq<T>{a,}) == @N(1));
CPP

# SCHEMA-018. Each binder form, refused at the binder.
reject "1:34|mathematical declaration 's': $(shadow x)" <<'CPP'
law s(@Type T,T x) proves(forall(T x){ x == x });
CPP
reject "1:47|mathematical declaration 's': $(shadow x)" <<'CPP'
law s(@Type T,T y) proves(forall(T x){ forall(T x){ x == x } });
CPP
reject "1:34|mathematical declaration 's': $(shadow x)" <<'CPP'
law s(@Type T,T x) proves(exists(T x){ x == x });
CPP
reject "1:63|mathematical declaration 's': $(shadow x)" <<'CPP'
law s(@Type T,@Fn<@Fn<T,T>,@Prop> P,T x) expects(h : P(lambda(T x){ x })) proves(P(lambda(T x){ x }));
CPP
reject "2:60|mathematical declaration 's': $(shadow p)" <<'CPP'
@inductive Count { Zero; Succ(Count); }
law s(Count c,Count p) proves(match(c){ Zero => true, Succ(p) => true });
CPP
reject "1:58|mathematical declaration 's': $(shadow h)" <<'CPP'
law s(@Type T,T x,T y) expects(h : x == y) proves(forall(T h){ h == h });
CPP
reject "1:54|mathematical declaration 's': $(shadow x)" <<'CPP'
law s(@Type T,@Fn<T,@Prop> P,T x) expects(h : forall(T x){ P(x) }) proves(P(x));
CPP
reject "1:5|mathematical declaration 's': $(shadow x)" <<'CPP'
law s(@Type T,T x) expects(x : x == x) proves(x == x);
CPP
reject "3:5|mathematical declaration 's': the name 'x' is already bound in this proof at 's'" <<'CPP'
law s(@Type T,T x) proves(x == x)
{
    let x : x == x = x;
}
CPP
reject "6:9|mathematical declaration 's': the name 'k' is already bound in this proof at 's'" <<'CPP'
@inductive Count { Zero; Succ(Count); }
law s(@Fn<Count,@Prop> P,Count c,Count k) expects(z : P(Zero),t : forall(Count y){ P(Succ(y)) }) proves(P(c))
{
    induction c {
        Zero => { exact z; }
        Succ(k) => { exact t(k); }
    }
}
CPP
reject "6:9|mathematical declaration 's': the name 'k' is already bound in this proof at 's'" <<'CPP'
@inductive Count { Zero; Succ(Count); }
law s(@Fn<Count,@Prop> P,Count c,Count k) expects(z : P(Zero),t : forall(Count y){ P(Succ(y)) }) proves(P(c))
{
    cases c {
        Count::Zero => { assume h : c == Zero; rewrite h; exact z; }
        Count::Succ(k) => { exact t(k); }
    }
}
CPP

# Disjoint scopes reuse a name.
accept <<'CPP'
law s(@Type T,T y) proves((forall(T x){ x == x }) && (exists(T x){ x == y }));
CPP

# SCHEMA-018, section 8. A concrete mathematical Law is a C++ specification
# expression: a more local binder hides the parameter of its name, and the
# inner name is that binder, so the first two are proven and the third is
# not. The same Law with a type parameter or with a premise list is a
# mathematical declaration and refuses the binder.
accept <<'CPP'
law s(@N x) proves(forall(@N x){ x == x });
CPP
accept <<'CPP'
law u(@N x) expects(x == @N(3)) proves(exists(@N x){ x == @N(4) });
CPP
reject "1:5|law 't' is not proven" <<'CPP'
law t(@N x) expects(x == @N(3)) proves(forall(@N x){ x == @N(3) });
CPP
reject "1:35|mathematical declaration 's': $(shadow x)" <<'CPP'
law s(@Type T,@N x) proves(forall(@N x){ x == x });
CPP
reject "1:47|mathematical declaration 's': $(shadow x)" <<'CPP'
law s(@N x) expects(h : x == x) proves(forall(@N x){ x == x });
CPP
