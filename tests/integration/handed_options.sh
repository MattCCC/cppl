#!/usr/bin/env bash
# SPEC: ARITH-014
#
# `-Wp,` and `-Xpreprocessor` hand options to the compiler proper unread. Clang's
# driver gives them to the entire compile of a source, whatever they are, and
# none of them to the compile of preprocessed text. cppl compiles a unit holding
# C++L from its preprocessed text (COMPATIBILITY.md COMPAT-ARGS-001), so:
#
#   - what only says how the source reads, a macro, a header, a directory, is
#     read as Clang reads it, in every spelling builds use;
#   - what only says how preprocessed text or a dependency rule is written
#     changes neither what cppl reads nor the program;
#   - any other is refused by its name, since the program would be compiled
#     without it, and nothing is built;
#   - a unit without C++L is compiled with all of them, as clang++ compiles it.
set -euo pipefail

CPPL="$1"
FIXTURES="$2/handed_options"
WORK="$3"
CLANG="$4"

mkdir -p "$WORK"
run=$(mktemp -d "$WORK/handed-options.XXXXXX")
cd "$run"

fail() {
    echo "$1" >&2
    exit 1
}

# together <command...>: runs a case beside at most three others. `settle` waits
# for those that run, and ends the test where one failed.
running=()
settle() {
    local job failed=0
    for job in "${running[@]}"; do
        wait "$job" || failed=1
    done
    running=()
    [ "$failed" = 0 ] || exit 1
}
together() {
    ("$@") &
    running+=("$!")
    [ "${#running[@]}" -lt 4 ] || settle
}

# status <program>: what it returns.
status() {
    local code=0
    "./$1" || code=$?
    echo "$code"
}

sed -e 's/^verified //' -e '/^ *expects /d' -e '/^ *ensures /d' -e '/^law /,/;$/d' "$FIXTURES/steps.cpp" > ordinary.cpp
cp "$FIXTURES/read_once.hpp" .
if grep -Eq '^verified|^law|^ *ensures' ordinary.cpp; then
    fail "ordinary.cpp still holds C++L"
fi

# builds <name> <status> <cppl arguments...>: steps.cpp verifies, both of its
# contracts are reported proven, and the program returns <status>, as the one
# does that clang++ makes of the program without its contracts.
builds() {
    local name="$1" expected="$2"
    shift 2
    if ! "$CPPL" -std=c++17 "$FIXTURES/steps.cpp" "$@" -o "$name" --cppl-trust-report \
        > "$name.out" 2> "$name.err"; then
        tail -20 "$name.err" >&2
        fail "refused what should verify: $name ($*)"
    fi
    grep -Eq 'Function contracts proven: *2$' "$name.out" || fail "$name did not report its contracts proven"
    [ "$(status "$name")" = "$expected" ] || fail "$name returned $(status "$name") and not $expected ($*)"
    [ ! -e "$name.d" ] || mv "$name.d" "$name.cppl.d"
    "$CLANG" -std=c++17 ordinary.cpp "$@" -o "$name.clang" 2> "$name.clang.err" ||
        { tail -20 "$name.clang.err" >&2; fail "$name: clang++ did not build it ($*)"; }
    [ "$(status "$name.clang")" = "$expected" ] || fail "$name: clang++'s program returned otherwise ($*)"
}

# ---- how the source reads -----------------------------------------------------

together builds nothing 41
together builds macro 42 -Wp,-DSTEP=2u
together builds macro_apart 42 -Wp,-D,STEP=2u
together builds macro_next 42 -Xpreprocessor -DSTEP=2u
together builds macro_next_apart 42 -Xpreprocessor -D -Xpreprocessor STEP=2u
together builds macro_across 42 -Wp,-D -Xpreprocessor STEP=2u
together builds macro_after_its_own 43 -DSTEP=2u -Wp,-USTEP,-DSTEP=3u
together builds undefined 41 -DSTEP=2u -Wp,-USTEP
together builds forced 43 "-Wp,-include,$FIXTURES/include/forced.hpp"
together builds forced_macros 43 "-Wp,-imacros,$FIXTURES/include/forced.hpp"
together builds directory 43 "-Wp,-I,$FIXTURES/include,-include,forced.hpp"
together builds directory_joined 43 "-Wp,-I$FIXTURES/include" -Xpreprocessor -include -Xpreprocessor forced.hpp
together builds system_directory 43 "-Wp,-isystem,$FIXTURES/include" -Wp,-include,forced.hpp
together builds hardened 41 -O1 -Wp,-D_FORTIFY_SOURCE=3,-D_GLIBCXX_ASSERTIONS
together builds no_system_macros 41 -Wp,-undef

# ---- how preprocessed text and a rule are written -------------------------------

for option in -C -CC -P -dD -dI -H -v; do
    together builds "prints$option" 41 "-Wp,$option"
    together builds "prints_next$option" 42 -Xpreprocessor "$option" -Wp,-DSTEP=2u
done
together builds prints_and_reads 42 -Wp,-CC,-dI,-DSTEP=2u,-P

# rules <option>: the rule is the one that Clang writes with the option, and the
# questions that cppl asks of Clang name their own.
rules() {
    local option="$1" name target
    name=rule$(printf '%s' "$option" | tr -c 'a-zA-Z\n' '_')
    builds "$name" 42 -MD -MF "$name.d" "-Wp,$option,-DSTEP=2u"
    "$CLANG" -std=c++17 -E "$FIXTURES/steps.cpp" -MD -MF "$name.clang.d" -MT "$name" "-Wp,$option" \
        -o "$name.i" 2> /dev/null || fail "clang++ did not preprocess with $option"
    [ -s "$name.cppl.d" ] || fail "$name wrote no rule"
    for target in name first second; do
        if grep -Eq "^([^:]* )?$target( [^:]*)?:" "$name.clang.d"; then
            grep -Eq "^([^:]* )?$target( [^:]*)?:" "$name.cppl.d" || fail "the rule of $name lost its target '$target'"
        fi
    done
    [ "$(grep -c '^[^ ].*read_once.hpp:$' "$name.cppl.d" || true)" = \
        "$(grep -c '^[^ ].*read_once.hpp:$' "$name.clang.d" || true)" ] ||
        fail "the rule of $name lost the targets that -MP adds"
    "$CPPL" -std=c++17 -c "$FIXTURES/steps.cpp" "-Wp,$option" -o "$name.o" "--cppl-emit-interface=$name.cppli" \
        2> "$name.interface.err" || { tail -20 "$name.interface.err" >&2; fail "no interface was written with $option"; }
    [ -s "$name.cppli" ] || fail "the interface written with $option is empty"
}
for option in -MT,name -MQ,name -MTname -MP -MT,first,-MT,second; do
    together rules "$option"
done

# ---- what the compile would lose --------------------------------------------------

lost='would not reach that compile \(COMPAT-ARGS-001\)'

# refuses <option>: steps.cpp is refused by the option's name in both spellings,
# with what to write instead, and no program is left.
refuses() {
    local option="$1" words name written reason
    name=lost$(printf '%s' "$option" | tr -c 'a-zA-Z0-9\n' '_')
    words=("-Wp,$option")
    [[ "$option" == *,* ]] || words+=("-Xpreprocessor $option")
    for written in "${words[@]}"; do
        read -ra given <<< "$written"
        if "$CPPL" -std=c++17 "$FIXTURES/steps.cpp" "${given[@]}" -o "$name" > "$name.out" 2> "$name.err"; then
            fail "'$written' was lost without a word"
        fi
        [ ! -e "$name" ] || fail "'$written' was refused, and a program was built"
        reason=$(grep -E -- "$lost" "$name.err" || true)
        [[ "$reason" == *"and '${option%%,*}', which "* ]] || {
            tail -20 "$name.err" >&2
            fail "'$written' was refused, but not because the compile loses it"
        }
        grep -Fq -- "-Xclang ${option%%,*}" "$name.err" || fail "the refusal of '$written' does not say what to write"
    done
}
for option in -fopenmp -fno-rtti -O2 -fno-signed-char -ffast-math -fms-extensions -w -Wall \
    -fno-dollars-in-identifiers -std=c++20 -main-file-name,other.cpp; do
    together refuses "$option"
done

# stops <name> <cppl arguments...>: refused, by cppl or by Clang, and no program is
# left: options that Clang's compiler proper does not know or that have no value,
# and those with which it prints something else than the text of the unit.
stops() {
    local name="$1"
    shift
    if "$CPPL" -std=c++17 "$FIXTURES/steps.cpp" "$@" -o "$name" > "$name.out" 2> "$name.err"; then
        fail "accepted what must be refused: $name ($*)"
    fi
    [ -s "$name.err" ] || fail "$name was refused without a word ($*)"
    [ ! -e "$name" ] || fail "$name was refused, and a program was built ($*)"
}
together stops unknown_option -Wp,-no-such-option
together stops no_value -Wp,-D
together stops only_macros -Wp,-dM
together stops only_preprocess -Wp,-E
together stops directives_only -Wp,-fdirectives-only
together stops no_whitespace -Wp,-fminimize-whitespace
together stops other_line_markers -Wp,-fuse-line-directives

# Clang's driver reads the option itself, and the compile has it.
together builds itself 41 -funsigned-char
together builds handed_to_every_compile 41 -Xclang -fno-signed-char

# ---- a unit without C++L --------------------------------------------------------

# plain <name> <options...>: plain.cpp is compiled with them, as clang++ does, and
# steps.cpp beside it is refused.
plain() {
    local name="$1"
    shift
    "$CPPL" "$FIXTURES/plain.cpp" "$@" -o "$name" 2> "$name.err" ||
        { tail -20 "$name.err" >&2; fail "'$*' was refused for a unit without C++L"; }
    "$CLANG" "$FIXTURES/plain.cpp" "$@" -o "$name.clang" 2> /dev/null || fail "clang++ did not build plain.cpp"
    if [ "$(status "$name")" != 7 ] || [ "$(status "$name.clang")" != 7 ]; then
        fail "'$*' did not reach the plain unit"
    fi
    mkdir "$name.both"
    if (cd "$name.both" && "$CPPL" -std=c++17 -c "$FIXTURES/plain.cpp" "$FIXTURES/steps.cpp" "$@" 2> both.err); then
        fail "'$*' was lost in a command of two units"
    fi
    grep -Eq -- "steps.cpp.*'-fopenmp'.*$lost" "$name.both/both.err" ||
        { tail -20 "$name.both/both.err" >&2; fail "two units were refused for another reason"; }
}
together plain plain_joined -Wp,-fopenmp
together plain plain_next -Xpreprocessor -fopenmp

# A unit without C++L that is compiled from its preprocessed text all the same
# would lose the option as one that holds C++L does.
"$CPPL" "$FIXTURES/text_alone.cpp" -Wp,-DSTEP=2u -o text_alone 2> text_alone.err ||
    { tail -20 text_alone.err >&2; fail "refused a unit that names a domain in a string alone"; }
[ "$(status text_alone)" = 7 ] || fail "the name of a domain in a string was changed"
if "$CPPL" "$FIXTURES/text_alone.cpp" -Wp,-fopenmp -o text_lost 2> text_lost.err; then
    fail "'-Wp,-fopenmp' was lost in a unit compiled from its preprocessed text"
fi
[ ! -e text_lost ] || fail "'-Wp,-fopenmp' was refused, and a program was built"
grep -Eq -- "$lost" text_lost.err || { tail -20 text_lost.err >&2; fail "text_alone.cpp was refused for another reason"; }

# The profile checks the domain as the text reads, and names what it does not see.
if "$CPPL" --cppl-profile=memory-safe-strict "$FIXTURES/plain.cpp" -Wp,-fopenmp -o strict > strict.out 2> strict.err; then
    fail "the strict profile did not see that '-Wp,-fopenmp' changes the unit"
fi
grep -Fq -- "-fopenmp" strict.err || { tail -20 strict.err >&2; fail "the strict profile does not name -fopenmp"; }

settle
echo "options handed on: read, printed and refused as they have to be"
