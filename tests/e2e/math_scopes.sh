#!/usr/bin/env bash
# SPEC: SCOPE-001 SCOPE-002 SCHEMA-018 SCHEMA-040
# Mathematical declarations in namespaces: a definition, a type and a
# constructor are found in their namespace and in those within it, by the
# statement of a Law, by another declaration and by a written proof. Nothing
# outside finds them, and their names are distinct in the whole unit.
set -euo pipefail
cppl=$1
fixtures=$2
recheck=$5
mkdir -p "$3"
work=$(mktemp -d "$3/math-scopes.XXXXXXXX")

accepted=$fixtures/math_scopes.cpp
for std in c++17 c++20 c++23; do
    "$cppl" -std=$std -fsyntax-only "$accepted" --cppl-emit-evidence="$work/accepted.$std.ev"
done
cmp "$work/accepted.c++17.ev" "$work/accepted.c++20.ev"
cmp "$work/accepted.c++20.ev" "$work/accepted.c++23.ev"

# Every Law is a claim of its own, proven without an assumption.
"$recheck" "$work/accepted.c++20.ev" > "$work/report"
grep -Eq '([0-9]+) proven assumption-free, 0 proven relative to trusted premises, 0 trusted, 0 rejected of \1 obligations,' \
    "$work/report"
grep -oE '^law [A-Za-z_]+' "$accepted" | cut -d' ' -f2 > "$work/laws"
[ "$(wc -l < "$work/laws")" -eq 15 ]
while IFS= read -r law; do
    grep -Fq "law proposition '$law' " "$work/report" || { echo "no claim of $law" >&2; exit 1; }
done < "$work/laws"

# What is erased leaves the program that the C++ of the file is.
"$cppl" -std=c++20 "$accepted" -o "$work/program"
[ "$("$work/program")" = 42 ]

# refuse NAME LINE:COLUMN TEXT: the unit is refused by that one error at that
# place, and writes no evidence.
refuse() {
    local name=$1 place=$2 text=$3
    for std in c++17 c++20 c++23; do
        if "$cppl" -std=$std -fsyntax-only "$fixtures/negative/math_scopes/$name.cpp" \
            --cppl-emit-evidence="$work/$name.ev" 2> "$work/$name.err"; then
            echo "$name was accepted under $std" >&2
            exit 1
        fi
        grep -Fq "$name.cpp:$place: error [cppl-syntax]: $text" "$work/$name.err" ||
            { cat "$work/$name.err" >&2; exit 1; }
        [ "$(grep -c 'error \[cppl-syntax\]' "$work/$name.err")" = 1 ] || { cat "$work/$name.err" >&2; exit 1; }
        test ! -e "$work/$name.ev"
    done
}

scope="a declaration of a namespace is found only in it and in those within it (SCOPE-001)"
refuse statement 9:5 "mathematical declaration 'statement': $scope at 'doubled'"
refuse beside 9:5 "mathematical declaration 'beside': $scope at 'doubled'"
refuse type 10:5 "mathematical declaration 'type': $scope at 'Light'"
refuse constructor 10:1 "mathematical declaration 'constructor': $scope at 'Stop'"
refuse proof 13:5 "mathematical declaration 'proof_body': $scope at 'doubled'"
refuse scalar_proof 9:5 "mathematical declaration 'scalar_proof': $scope at 'doubled'"
refuse binder 9:5 "mathematical declaration 'binder': ambiguous binder at 'doubled'"
refuse two_namespaces 9:1 "mathematical declaration 'doubled': duplicate declaration at 'doubled'"
refuse claim 7:5 \
    "mathematical declaration 'DifferenceReflexive': a quotient, definition or lift of the unit states a claim under this name (SCHEMA-040)"
refuse in_class 5:5 "'@def' begins a mathematical declaration only at namespace scope"
refuse unfinished 3:1 "mathematical declaration 'unfinished': unexpected closing brace in mathematical declaration"
