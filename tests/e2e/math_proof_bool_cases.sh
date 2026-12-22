#!/usr/bin/env bash
# SPEC: SCHEMA-083 CASE-004
# `cases b { true => { ... } false => { ... } }` in the body of a
# mathematical Law splits a `bool` value into its two values; each arm is
# proven under its case, and the exhaustiveness claim `b == true || b ==
# false` is checked like every other claim.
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
