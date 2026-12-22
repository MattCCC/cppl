#!/usr/bin/env bash
# SPEC: SCHEMA-083 SCHEMA-095 CASE-004
# `cases b { true => { ... } false => { ... } }` in the body of a
# mathematical Law splits a `bool` value into its two values; each arm is
# proven under its case, and the exhaustiveness claim `b == true || b ==
# false` is checked like every other claim. A Law without a body gets the
# cases of a Boolean term that is no binder: the statement generalized over
# the term is a claim of its own, and the Law is its instance at the term.
set -euo pipefail
cppl=$1
recheck=$5
mkdir -p "$3"
cd "$(mktemp -d "$3/bool-cases.XXXXXXXX")"

# proven NAME: every claim of the unit is proven, none assumed.
proven() {
    local name=$1
    cat > "$name.cpp"
    for std in c++17 c++20 c++23; do
        "$cppl" -std=$std -fsyntax-only "$name.cpp" --cppl-emit-evidence="$name.$std.ev"
        "$recheck" "$name.$std.ev" > "$name.report.$std"
        grep -Eq '([0-9]+) proven assumption-free, 0 proven relative to trusted premises, 0 trusted, 0 rejected of \1 obligations,' \
            "$name.report.$std"
    done
    cmp "$name.c++17.ev" "$name.c++20.ev"
    cmp "$name.c++20.ev" "$name.c++23.ev"
}

refuse() {
    local name=$1 message=$2
    cat > "$name.cpp"
    for std in c++17 c++20 c++23; do
        if "$cppl" -std=$std -fsyntax-only "$name.cpp" --cppl-emit-evidence="$name.ev" 2> "$name.err"; then
            echo "$name was accepted under $std" >&2
            exit 1
        fi
        grep -Fq "$message" "$name.err" || { cat "$name.err" >&2; exit 1; }
        test ! -e "$name.ev"
    done
}

proven truth <<'CPP'
law both(@Fn<bool,@Prop> P,bool b) expects(t : P(true),f : P(false)) proves(P(b))
{
    cases b {
        true => { assume h : b == true; rewrite h; exact t; }
        false => { assume h : b == false; rewrite h; exact f; }
    }
}
CPP

refuse missing "the case 'false' has neither an arm nor an omission" <<'CPP'
law missing(@Fn<bool,@Prop> P,bool b) expects(t : P(true),f : P(false)) proves(P(b))
{
    cases b {
        true => { assume h : b == true; rewrite h; exact t; }
    }
}
CPP

refuse twice "the case 'true' is covered twice" <<'CPP'
law twice(@Fn<bool,@Prop> P,bool b) expects(t : P(true),f : P(false)) proves(P(b))
{
    cases b {
        true => { assume h : b == true; rewrite h; exact t; }
        true => { assume h : b == true; rewrite h; exact t; }
        false => { assume h : b == false; rewrite h; exact f; }
    }
}
CPP

# SCHEMA-095. A truth value that is no binder: a call of a function
# parameter and a read of a sequence. The statement over a fresh `bool`
# variable in place of the term is claimed and split by the reader, and the
# Law is that claim at the term.
proven applied <<'CPP'
law applied(@Type A,@Fn<bool,@Prop> P,@Fn<A,bool> f,A x) expects(t : P(true),e : P(false)) proves(P(f(x)));
CPP
# The generalized claim is the one the reader splits.
grep -Fq '(cases 0)' applied.c++20.ev

# The read names the fact that states its bound, in the claim at the term too.
proven stored <<'CPP'
law stored(@Fn<bool,@Prop> P,@Seq<bool> s,@N i) expects(h : i < size(s),t : P(true),e : P(false))
    proves(P(s[i]));
CPP

# Two independent terms: the generalization over the first needs the cases
# of the second, and the four cases prove it.
proven paired <<'CPP'
law paired(@Type A,@Fn<bool,bool,@Prop> P,@Fn<A,bool> f,@Fn<A,bool> g,A x,A y)
    expects(P(true,true),P(true,false),P(false,true),P(false,false)) proves(P(f(x),g(y)));
CPP

# SCHEMA-083 on such a term: the arms name the two equations of the term.
proven written <<'CPP'
law written(@Type A,@Fn<bool,@Prop> P,@Fn<A,bool> f,A x) expects(t : P(true),e : P(false)) proves(P(f(x)))
{
    cases f(x) {
        true => { assume h : f(x) == true; rewrite h; exact t; }
        false => { assume h : f(x) == false; rewrite h; exact e; }
    }
}
CPP

# The cases of a term prove nothing that fails in one of them, and say
# nothing about another term.
refuse partial "typed Law is not proven" <<'CPP'
law partial(@Type A,@Fn<bool,@Prop> P,@Fn<A,bool> f,A x) expects(t : P(true)) proves(P(f(x)));
CPP

refuse unrelated "typed Law is not proven" <<'CPP'
law unrelated(@Type A,@Fn<bool,@Prop> P,@Fn<A,bool> f,A x,A y) expects(t : P(f(y))) proves(P(f(x)));
CPP

refuse halved "typed Law is not proven" <<'CPP'
law halved(@Type A,@Fn<bool,bool,@Prop> P,@Fn<A,bool> f,@Fn<A,bool> g,A x,A y)
    expects(P(true,true),P(true,false),P(false,true)) proves(P(f(x),g(y)));
CPP

# A term of any other type has no cases.
refuse rigid "'cases' splits a disjunction in scope or a value of an inductive type" <<'CPP'
law rigid(@Type A,@Fn<A,@Prop> P,@Fn<A,A> g,A x) expects(t : P(g(x))) proves(P(g(x)))
{
    cases g(x) {
        true => { exact t; }
        false => { exact t; }
    }
}
CPP
