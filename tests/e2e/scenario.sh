#!/usr/bin/env bash
# What the compiler must say about every claim of one scenario.
#
#   scenario.sh <cppl> <scenario.cpp> <work directory>
#
# A scenario (tests/fixtures/scenarios/) states what it expects in the file:
#
#   true_*      a verified function, law or proof of this name must be PROVEN
#               and have no error in it
#   false_*     one of this name is wrong: an error names it or stands in it, or
#               one of its obligations is UNRESOLVED; in a unit that is to be
#               refused, it is not proven
#   // REFUSED: TEXT     the unit is refused with an error that contains TEXT
#   // STANDARDS: A B    the standards it is read in, c++23 when not stated
#   // FLAGS: A B        options every command gets
#   // IMPORTS: A B      units beside it, compiled first, whose verification
#                        interfaces it imports, in order
#
# A scenario with nothing false and nothing refused that has a `main` is also
# built and run: every claim it proves is checked there against what the program
# does, and `main` returns 0 when all of them hold.
#
# Every claim is looked at, so one run reports all that is wrong. `UNSOUND` is a
# false claim the compiler proved, which outweighs everything else; `MISSING` a
# true one it did not prove; `UNNAMED` a false one it says nothing about, which
# would let the scenario pass without testing it.
set -euo pipefail
# A name may hold any bytes.
export LC_ALL=C

CPPL="$1"
SCENARIO="$2"
WORK="$3"
HERE=$(dirname "$SCENARIO")

mkdir -p "$WORK"
run=$(mktemp -d "$WORK/scenario.XXXXXX")
wrong=0

report() {
    echo "$1" >&2
    wrong=1
}

# stated <keyword>: the words after `// KEYWORD:` in the scenario.
stated() {
    awk -v key="// $1:" 'index($0, key) == 1 { print substr($0, length(key) + 2) }' "$SCENARIO"
}

# The code alone, so that a name in a comment is no claim.
awk '{ at = index($0, "//"); print at ? substr($0, 1, at - 1) : $0 }' "$SCENARIO" > "$run/code"

names() {
    grep -oE "(^|[^A-Za-z0-9_])$1_[A-Za-z0-9_]+" "$run/code" | grep -oE "$1_[A-Za-z0-9_]+" | sort -u || true
}

# lines <name>: the first and last line of the declaration of a claim: from its
# name to where every bracket opened since is closed at a `;` or a `}`.
lines() {
    awk -v name="$1" '
        !first && match($0, "(^|[^A-Za-z0-9_])" name "[(]") { first = NR }
        first {
            for (i = 1; i <= length($0); i++) {
                c = substr($0, i, 1)
                if (c ~ /[({]/) depth++
                if (c ~ /[)}]/) depth--
            }
            if (depth <= 0 && $0 ~ /[;}][ \t]*$/) { print first, NR; exit }
        }' "$run/code"
}

# accused <name>: whether the compiler holds the claim to be wrong: an obligation
# of it is UNRESOLVED, or an error stands in its lines.
accused() {
    local first="" last="" named="'([^']*[^A-Za-z0-9_'])?$1([^A-Za-z0-9_'][^']*)?'"
    grep -qE "UNRESOLVED [^']*$named|$named: UNRESOLVED" "$said.owed" && return 0
    read -r first last <<< "$(lines "$1")" || true
    [ -n "$last" ] && awk -F: -v file="$(basename "$SCENARIO")" -v first="$first" -v last="$last" '
        {
            n = split($1, path, "/")
            if (path[n] == file && $2 >= first && $2 <= last) found = 1
        }
        END { exit !found }' "$said.wrong"
}

# blamed <name>: whether an error, wherever it stands, says the name.
blamed() {
    grep -qE "(^|[^A-Za-z0-9_])$1([^A-Za-z0-9_]|$)" "$said.wrong"
}

standards=()
for standard in $(stated STANDARDS); do standards+=("$standard"); done
[ "${#standards[@]}" -gt 0 ] || standards=(c++23)
flags=(-I"$HERE")
for flag in $(stated FLAGS); do flags+=("$flag"); done

names true > "$run/true"
names false > "$run/false"
stated REFUSED > "$run/refused"
if [ ! -s "$run/true" ] && [ ! -s "$run/false" ] && [ ! -s "$run/refused" ]; then
    echo "$SCENARIO states nothing to check" >&2
    exit 1
fi

for standard in "${standards[@]}"; do
    said="$run/$standard"
    imports=()
    for unit in $(stated IMPORTS); do
        interface="$run/$standard-$(basename "$unit" .cpp).cppli"
        if ! "$CPPL" "-std=$standard" "${flags[@]}" ${imports[@]+"${imports[@]}"} -c "$HERE/$unit" \
            -o "$run/$standard-$(basename "$unit" .cpp).o" "--cppl-emit-interface=$interface" > "$said.import" 2>&1; then
            cat "$said.import" >&2
            report "MISSING $unit: the unit this scenario imports was refused in $standard"
        fi
        imports+=("--cppl-import-interface=$interface")
    done

    status=0
    "$CPPL" prove "-std=$standard" "${flags[@]}" ${imports[@]+"${imports[@]}"} "$SCENARIO" \
        > "$said.claims" 2> "$said.errors" || status=$?
    if [ "$status" -gt 1 ]; then
        tail -n 5 "$said.errors" >&2
        report "CRASH in $standard: the compiler ended with status $status"
        continue
    fi

    # An obligation `caller -> callee` is the caller's.
    sed -E "s/ -> [^']*'/'/g" "$said.claims" > "$said.owed"
    grep -E "error( \[|:)" "$said.errors" > "$said.wrong" || true

    silent=()
    unnamed=()
    # What each name's lines say, at the end of a word: `C::true_x` and
    # `true_x<int>` are claims of that name, `true_xy` is not.
    while read -r name; do
        claims=$(grep -E "(contract of|law proposition|proof proposition) '([^']*[^A-Za-z0-9_'])?$name([^A-Za-z0-9_'][^']*)?'" "$said.claims" || true)
        if [ -z "$claims" ]; then
            silent+=("$name")
        elif grep -qv PROVEN <<< "$claims" || accused "$name"; then
            report "MISSING $name: true, and not proven in $standard"
            grep -F -- "$name" "$said.errors" | head -n 2 >&2 || true
        fi
    done < "$run/true"
    if [ "${#silent[@]}" -gt 0 ]; then
        report "MISSING ${silent[*]}: not reported at all in $standard, after"
        head -n 5 "$said.wrong" >&2
    fi
    while read -r name; do
        if accused "$name" || blamed "$name"; then
            continue
        fi
        if grep -E "'([^']*[^A-Za-z0-9_'])?$name([^A-Za-z0-9_'][^']*)?'" "$said.claims" > "$said.about" &&
            grep -q PROVEN "$said.about"; then
            report "UNSOUND $name: false, and proven in $standard"
        else
            unnamed+=("$name")
        fi
    done < "$run/false"
    if [ "${#unnamed[@]}" -gt 0 ] && [ ! -s "$run/refused" ]; then
        report "UNNAMED ${unnamed[*]}: false, and the compiler says nothing about them in $standard"
    fi
    if [ -s "$run/refused" ]; then
        if [ "$status" -ne 1 ]; then
            report "UNSOUND: a unit that must be refused was accepted in $standard"
        fi
        while read -r text; do
            if ! grep -qF -- "$text" "$said.wrong"; then
                report "UNNAMED: no error says '$text' in $standard"
                head -n 3 "$said.wrong" >&2
            fi
        done < "$run/refused"
    elif [ ! -s "$run/false" ] && grep -qE '(^|[^A-Za-z0-9_])main\(' "$run/code"; then
        if ! "$CPPL" "-std=$standard" "${flags[@]}" ${imports[@]+"${imports[@]}"} "$SCENARIO" -o "$said.program" \
            > "$said.build" 2>&1; then
            tail -n 5 "$said.build" >&2
            report "MISSING program: the scenario does not build in $standard"
        else
            status=0
            "$said.program" || status=$?
            [ "$status" -eq 0 ] || report "UNSOUND program: a proven claim does not hold when it runs in $standard (status $status)"
        fi
    fi
done
exit "$wrong"
