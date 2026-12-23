#!/usr/bin/env bash
# SPEC: SCHEMA-098 SCHEMA-099 SCHEMA-034 SCHEMA-035 SCHEMA-074
# The body of a mathematical Law cites an earlier Law of the unit that is no
# typed claim: a concrete Law or a scalar one. The statement of that Law, read
# as a mathematical Law, becomes a typed claim of its own beside the Law's own
# obligation, proven once however many bodies cite it and checked again by
# `cppl-recheck`. A Law that no mathematical Law states, one stated later and
# one that is false are refused by name, and so is a use that the cited Law does
# not support.
set -euo pipefail
cppl=$1
fixtures=$2
recheck=$5
root=$(cd "$(dirname "$0")/../.." && pwd)
mkdir -p "$3"
work=$(mktemp -d "$3/cited-laws.XXXXXXXX")

# Every Law of the fixture is proven, none assumed, and the evidence is the
# same under each language standard.
accepted=$fixtures/math_cited_laws.cpp
for std in c++17 c++20 c++23; do
    "$cppl" -std=$std -fsyntax-only "$accepted" --cppl-emit-evidence="$work/accepted.$std.ev"
    "$recheck" "$work/accepted.$std.ev" > "$work/accepted.$std.report"
    grep -Eq '([0-9]+) proven assumption-free, 0 proven relative to trusted premises, 0 trusted, 0 rejected of \1 obligations,' \
        "$work/accepted.$std.report"
done
cmp "$work/accepted.c++17.ev" "$work/accepted.c++20.ev"
cmp "$work/accepted.c++20.ev" "$work/accepted.c++23.ev"

# A cited Law keeps its own obligation and has one typed claim beside it, also
# where two bodies cite it (`half`, `square_nonneg`, `divided`).
for name in square_nonneg half next_square_nonneg power_at divided quotient_and_rest natural_quotient difference \
    step_at below_next read_or either left_below only_right unset doubled typed_equality hidden; do
    [ "$(grep -c "law proposition '$name' " "$work/accepted.c++20.report")" = 2 ] ||
        { echo "$name does not have two obligations" >&2; exit 1; }
    grep -Eq "obligation typed:[a-z0-9:]+: law proposition '$name' " "$work/accepted.c++20.report"
done

# A unit that imports the interface takes the claims from it and states the
# same obligations.
"$cppl" -std=c++20 -c "$accepted" -o "$work/accepted.o" --cppl-emit-interface="$work/accepted.cppli"
"$cppl" -std=c++20 -fsyntax-only "$accepted" --cppl-import-interface="$work/accepted.cppli" \
    --cppl-emit-evidence="$work/imported.ev"
"$recheck" "$work/imported.ev" > "$work/imported.report"
grep -Eq '([0-9]+) proven assumption-free, 0 proven relative to trusted premises, 0 trusted, 0 rejected of \1 obligations,' \
    "$work/imported.report"
diff <(grep -o "^PROVEN obligation [^ ]*" "$work/accepted.c++20.report") \
    <(grep -o "^PROVEN obligation [^ ]*" "$work/imported.report")

# The Laws of the rendered library are cited as any others.
library=$fixtures/math_cited_library.cpp
"$cppl" -std=c++20 -fsyntax-only -I"$root/stdlib/include" "$library" --cppl-emit-evidence="$work/library.ev"
"$recheck" "$work/library.ev" > "$work/library.report"
grep -Eq '([0-9]+) proven assumption-free, 0 proven relative to trusted premises, 0 trusted, 0 rejected of \1 obligations,' \
    "$work/library.report"
for name in math_Z_square_nonneg math_Z_abs_mul math_Nat_sub_add math_Bool_negb_orb; do
    grep -Eq "obligation typed:[a-z0-9:]+: law proposition '$name' " "$work/library.report"
done

# refuse NAME PHASE TEXT: the unit is refused by that one error, which says
# TEXT, and writes no evidence.
refuse() {
    local name=$1 phase=$2 text=$3
    for std in c++17 c++20 c++23; do
        if "$cppl" -std=$std -fsyntax-only "$fixtures/negative/math_cited_laws/$name.cpp" \
            --cppl-emit-evidence="$work/$name.ev" 2> "$work/$name.err"; then
            echo "$name was accepted under $std" >&2
            exit 1
        fi
        grep -Fq "error [$phase]: $text" "$work/$name.err" || { cat "$work/$name.err" >&2; exit 1; }
        [ "$(grep -c ': error ' "$work/$name.err")" = 1 ] || { cat "$work/$name.err" >&2; exit 1; }
        test ! -e "$work/$name.ev"
    done
}

# Only a Law stated before the citing one is an earlier Law (SCHEMA-018).
refuse later_law cppl-syntax \
    "mathematical declaration 'later_law': incompatible parametric Law application: 'square_nonneg' is neither a fact in scope nor an earlier Law"

# The statement of the cited Law is proven, not taken over.
refuse false_law kernel-rejection \
    "mathematical declaration 'false_law': 'square_same' is an earlier Law, but its statement, read as a mathematical Law, is not proven: typed Law is not proven (SCHEMA-098)"

# The cited Law gives its conclusion at the arguments and no more, and its
# premises are owed there (PROOF-016).
refuse false_use kernel-rejection "law 'false_use' is not proven"
refuse unowed_premise kernel-rejection "law 'unowed_premise' is not proven"

# A Law that no mathematical Law states.
cited="is an earlier Law, but"
refuse trusted_law cppl-syntax \
    "mathematical declaration 'trusted_law': 'square_nonneg' $cited it is trusted, and a mathematical Law is proven without assumptions (SCHEMA-098)"
refuse member_law cppl-syntax \
    "mathematical declaration 'member_law': 'count_same' $cited it is a member of the class 'Counter' (SCHEMA-098)"
refuse parameter_law cppl-syntax \
    "mathematical declaration 'parameter_law': 'sum_commutes' $cited it has a parameter of a C++ type, which begins with 'unsigned', and a mathematical Law is stated over mathematical domains (SCHEMA-098)"
refuse repeated_law cppl-syntax \
    "mathematical declaration 'repeated_law': 'nonneg' $cited the unit states more than one Law of that name (SCHEMA-098)"
unread="$cited its statement does not read as a mathematical Law:"
refuse converted_law cppl-syntax \
    "mathematical declaration 'converted_law': 'converted' $unread '@N(e)' of an integer, which owes '@Z(0) <= e' (SCHEMA-032), has no typed node"
refuse directive_law cppl-syntax \
    "mathematical declaration 'directive_law': 'square_nonneg' $unread a preprocessor directive stands in it (SCHEMA-098)"
