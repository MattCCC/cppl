#!/usr/bin/env bash
# SPEC: EXISTS-001, EXISTS-003, SPECEXPR-002, SPECEXPR-008
#
# What a failed witness search says. An existential no candidate proves stays
# refused and UNRESOLVED, and the refusal names the binder's type, the values
# tried, how many terms of the goal and its premises were tried, and the
# bounds of the search; for a type with no closed term and none in scope it
# says that nothing could be tried. A premise defined at some value of an
# integer binder is proven by a witness; one defined at no value, or a
# sequence premise defined at some values only, is refused.
set -euo pipefail
CPPL="$1"
WORK="$3"
mkdir -p "$WORK"
run=$(mktemp -d "$WORK/existential-witnesses.XXXXXX")

compile() {
    local name="$1"
    cat > "$run/$name.cpp"
    echo 'int main() { return 0; }' >> "$run/$name.cpp"
    "$CPPL" -std=c++20 "$run/$name.cpp" -o "$run/$name" > "$run/$name.log" 2>&1
}

# reject <name> <diagnostic>...: the program on standard input is refused,
# writes no program, is not described as proven, and the log matches every
# diagnostic.
reject() {
    local name="$1"
    shift
    if compile "$name"; then
        echo "an existential no witness establishes was accepted: $name" >&2
        exit 1
    fi
    if [ -e "$run/$name" ]; then
        echo "a refused existential wrote a program: $name" >&2
        exit 1
    fi
    if grep -q 'PROVEN' "$run/$name.log" || ! grep -q 'status UNRESOLVED' "$run/$name.log"; then
        echo "a refused existential was not left UNRESOLVED: $name" >&2
        cat "$run/$name.log" >&2
        exit 1
    fi
    local diagnostic
    for diagnostic in "$@"; do
        if ! grep -Eq "$diagnostic" "$run/$name.log"; then
            echo "$name was not refused with: $diagnostic" >&2
            cat "$run/$name.log" >&2
            exit 1
        fi
    done
}

bounds='a search tries at most 24 candidates for one existential and 48 in all'

# No value is one more than itself: the closed values of u32 and the terms
# the goal names are tried, and none is a witness.
reject no_witness 'law .wrong. is not proven' \
    'no witness of type u32 was found among 4 candidates: the values (1, 0|0, 1), 4294967295 and 1 term the goal and its premises name' \
    "$bounds" <<'CPP'
law wrong(unsigned x) proves (exists (unsigned y) { Eq<unsigned>(y + 1u, y) });
CPP

# A premise defined at no value of its binder: 7u / (x - x) divides by zero
# at every x, so no witness makes it defined.
reject never_defined "each 'expects' clause of law 'never' must be well defined" \
    'no witness of type u32 was found among [0-9]+ candidates: the values 0, 1' "$bounds" <<'CPP'
law never(unsigned y)
    expects (exists (unsigned x) { 7u / (x - x) == y })
    proves (y == y);
CPP

# A sequence premise defined where the sequence is not empty only: it is not
# defined at every value, and no term names a sequence, so no witness can be
# tried.
reject some_sequence "each 'expects' clause of law 'some_sequence' must be well defined" \
    'no witness of type @Seq\[[0-9a-f]+\][^ ]* was tried: the kernel calculus has no closed term of it' <<'CPP'
law some_sequence(@Z e)
    expects (exists (@Seq<@Z> p) { at(p, @N(0)) == e })
    proves (e == e);
CPP

# With a sequence of the type in scope, that term is tried, and it is not
# shown nonempty.
reject scoped_sequence "each 'expects' clause of law 'scoped_sequence' must be well defined" \
    'no witness of type @Seq\[[0-9a-f]+\][^ ]* was found among 1 candidates: 1 term the goal and its premises name' \
    <<'CPP'
law scoped_sequence(@Seq<@Z> s, @Z e)
    expects (exists (@Seq<@Z> p) { at(p, @N(0)) == e })
    proves (e == e);
CPP

# The true counterparts: a premise defined at x = 1, and a sequence premise
# defined at every sequence, are proven.
compile some_value <<'CPP' || { cat "$run/some_value.log" >&2; exit 1; }
law some_value(unsigned y)
    expects (exists (unsigned x) { 7u / x == y })
    proves (y == y);
CPP
compile every_sequence <<'CPP' || { cat "$run/every_sequence.log" >&2; exit 1; }
law every_sequence(@Seq<@Z> s)
    expects (exists (@Seq<@N> p) { size(p) == size(s) && forall (@N i) { i < size(p) ==> at(p, i) == @N(0) } })
    proves (size(s) == size(s));
CPP
if grep -q 'no witness' "$run/some_value.log" "$run/every_sequence.log"; then
    echo "a proven existential reported a failed witness search" >&2
    exit 1
fi
