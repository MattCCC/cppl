#!/usr/bin/env bash
# SPEC: SCHEMA-008 SCHEMA-012 SCHEMA-027 SCHEMA-037
# Which Laws over domains are mathematical. A Law whose written proof names an
# earlier Law that is proven as a mathematical one is a mathematical Law
# itself, so that its proof passes types and cites typed claims; any other Law
# without a form of its own keeps its C++ reading. A Law that cannot be read so
# is refused with the reason, and what a mathematical Law writes in another way
# than a C++ one is named.
set -euo pipefail
cppl=$1
fixtures=$2
recheck=$5
mkdir -p "$3"
work=$(mktemp -d "$3/law-reading.XXXXXXXX")

# Every Law of the fixture is proven, none assumed, and the evidence is the
# same under each language standard.
accepted=$fixtures/math_law_reading.cpp
for std in c++17 c++20 c++23; do
    "$cppl" -std=$std -fsyntax-only "$accepted" --cppl-emit-evidence="$work/accepted.$std.ev"
    "$recheck" "$work/accepted.$std.ev" > "$work/accepted.$std.report"
    grep -Eq '([0-9]+) proven assumption-free, 0 proven relative to trusted premises, 0 trusted, 0 rejected of \1 obligations,' \
        "$work/accepted.$std.report"
done
cmp "$work/accepted.c++17.ev" "$work/accepted.c++20.ev"
cmp "$work/accepted.c++20.ev" "$work/accepted.c++23.ev"

# readings NAME: which obligations state the Law, `typed` for a claim of a
# mathematical Law and `ordinary` for the C++ reading.
readings() {
    grep "law proposition '$1' " "$work/accepted.c++20.report" |
        sed -E 's/^PROVEN obligation (typed:)?.*$/\1/; s/^typed:$/typed/; s/^$/ordinary/' | sort -u | tr '\n' ' '
}
for name in at_collections at_nested at_scalars at_light by_scalar then_one then_more in_binding in_arm of_truths \
    with_concrete; do
    [ "$(readings "$name")" = "typed " ] || { echo "$name: $(readings "$name")" >&2; exit 1; }
done
for name in stays bound_name bound_in_arm by_proof chained through; do
    [ "$(readings "$name")" = "ordinary " ] || { echo "$name: $(readings "$name")" >&2; exit 1; }
done
# The concrete Law that `with_concrete` cites is a claim beside its own
# obligation (SCHEMA-098).
[ "$(readings plus_zero)" = "ordinary typed " ]

# refuse NAME PHASE TEXT: the unit is refused by that one error, which says
# TEXT, and writes no evidence.
refuse() {
    local name=$1 phase=$2 text=$3
    for std in c++17 c++20 c++23; do
        if "$cppl" -std=$std -fsyntax-only "$fixtures/negative/math_law_reading/$name.cpp" \
            --cppl-emit-evidence="$work/$name.ev" 2> "$work/$name.err"; then
            echo "$name was accepted under $std" >&2
            exit 1
        fi
        grep -Fq "error [$phase]: $text" "$work/$name.err" || { cat "$work/$name.err" >&2; exit 1; }
        [ "$(grep -c ': error ' "$work/$name.err")" = 1 ] || { cat "$work/$name.err" >&2; exit 1; }
        test ! -e "$work/$name.ev"
    done
}

# The Law is proven like any other, over the types that its proof passes.
refuse false_conclusion kernel-rejection "law 'false_conclusion' is not proven"
refuse wrong_type cppl-syntax "mathematical declaration 'wrong_type': incompatible parametric Law application"

# A Law that no mathematical Law states.
named="is proven as a mathematical Law, so it is read as one itself, but"
refuse parameter_type cppl-syntax \
    "mathematical declaration 'parameter_type': its proof names 'same', which $named it has a parameter of a C++ type, which begins with 'unsigned', and a mathematical Law is stated over mathematical domains (SCHEMA-008)"
refuse member_proof cppl-syntax \
    "mathematical declaration 'member_proof': its proof names 'same', which $named it is a member of the class 'Counter' (SCHEMA-008)"
refuse native_holds cppl-syntax \
    "mathematical declaration 'native_holds': ambiguous Boolean intrinsic in a mathematical application"

# What a mathematical Law writes in another way.
numeral="a numeral of a mathematical Law is written with its domain, as '@N(0)' or '@Z(0)' (SCHEMA-027)"
refuse bare_numeral cppl-syntax "mathematical declaration 'bare_numeral': $numeral"
refuse scalar_numeral cppl-syntax "mathematical declaration 'scalar_numeral': $numeral"
refuse division cppl-syntax \
    "mathematical declaration 'division': a mathematical Law divides with 'truncDiv' over @Z and 'natDiv' over @N, not with '/' (SCHEMA-037)"
refuse remainder cppl-syntax \
    "mathematical declaration 'remainder': a mathematical Law takes a remainder with 'truncMod' over @Z and 'natMod' over @N, not with '%' (SCHEMA-037)"

# The name of a quotient inside a type is one of a mathematical type.
refuse quotient_element cppl-syntax \
    "mathematical declaration 'quotient_element': a quotient of one scalar is the type of a Law or lift parameter and stands nowhere else (SCHEMA-012) at 'Residue'"
