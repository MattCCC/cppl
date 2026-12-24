#!/usr/bin/env bash
# SPEC: SCHEMA-100 LAW-007 TU-004
# A unit states mathematical Laws of another one without their proofs. With the
# interface of that unit each of them is proven by the claims which the
# interface holds, issued again where the Law stands and checked again by the
# reader and the kernel; without it the unit is refused. A Law that states
# something else, in an unnamed namespace, under another name or as C++ takes
# nothing, and an interface that is damaged is refused. An interface names each
# Law that it has no room for, and a unit that states one is refused with that
# reason. What the interface of a library records does not depend on the order in
# which the command names its units.
set -euo pipefail
cppl=$1
fixtures=$2/typed_law_exchange
refused=$2/negative/typed_law_exchange
recheck=$5
root=$(cd "$(dirname "${BASH_SOURCE[0]}")/../.." && pwd)
mkdir -p "$3"
work=$(mktemp -d "$3/typed-law-exchange.XXXXXXXX")
cd "$work"
cp "$fixtures/"*.cpp "$refused/"*.cpp .

fail() {
    echo "typed_law_exchange: $1" >&2
    [ $# = 1 ] || cat "$2" >&2
    exit 1
}
# proven NAME: every obligation of NAME.ev is proven and none is assumed, from
# the document alone.
proven() {
    "$recheck" "$1.ev" > "$1.report"
    grep -Eq '([0-9]+) proven assumption-free, 0 proven relative to trusted premises, 0 trusted, 0 rejected of \1 obligations,' \
        "$1.report" || fail "$1 is not proven" "$1.report"
}
# claims LAW REPORT, records LAW INTERFACE: how many claims carry the name.
claims() {
    grep -c "law proposition '$1' at " "$2" || true
}
records() {
    grep -cE "^(law [0-9a-f]*|also) $1\$" "$2" || true
}
# same LAW EXPECTED ACTUAL: two numbers of claims.
same() {
    [ "$2" = "$3" ] || fail "$1: $3 claims in place of $2"
}

"$cppl" -std=c++20 -c provider.cpp -o provider.o --cppl-emit-interface=provider.cppli --cppl-emit-evidence=provider.ev
proven provider

"$cppl" -std=c++20 -c user.cpp -o user.o --cppl-import-interface=provider.cppli --cppl-emit-evidence=user.ev \
    --cppl-emit-interface=user.cppli
proven user

# Each claim of a Law comes from the interface, once, and so do those of the two
# Laws that a proof of another names and this unit does not state.
taken=0
for law in strong image_of_image image_there image_there_too image_once image_exists every_light twice_wider scaled \
    scaled_by_each wider; do
    same "$law" "$(records "$law" provider.cppli)" "$(claims "$law" user.report)"
    taken=$((taken + $(records "$law" provider.cppli)))
done
[ "$(records strong provider.cppli)" -gt 3 ] || fail "the proof of 'strong' has no claims of its own"
# One claim is recorded for two Laws, and another for a Law and a step of one.
grep -A 1 '^law [0-9a-f]* image_there$' provider.cppli > there
grep -Fxq 'also image_there_too' there || fail "'image_there' and 'image_there_too' have a claim each"
grep -A 1 '^law [0-9a-f]* image_of_image$' provider.cppli > once
grep -Fxq 'also image_once' once || fail "'image_once' has a claim of its own"
same "wider in the interface" 1 "$(records wider provider.cppli)"
# A Law that is no typed claim in the unit that proves it is none here either.
# The interface has a claim of each of them for the body that cites it, which
# is taken for the citation of the second.
for law in doubled power_at; do
    same "$law in the interface" 2 "$(records "$law" provider.cppli)"
done
same doubled 1 "$(claims doubled user.report)"
grep -Fq 'schema1 (scalar 0 (name_doubled 0)' user.ev || fail "'doubled' has no scalar certificate"
same power_at 2 "$(claims power_at user.report)"
same "from the interface" $((taken + 2)) "$(grep -c 'typed Law imported from provider.cppli' user.ev)"
# A claim that states something else is not left behind. Where this unit proves
# its own Law, no note speaks of that claim.
same "only_here in the interface" 1 "$(records only_here provider.cppli)"
same only_here 1 "$(claims only_here user.report)"
same image_doubled 1 "$(claims image_doubled user.report)"
proposition=$(sed -nE "s/^PROVEN obligation ([^:]*): law proposition 'image_doubled' at .*/\1/p" user.report)
"$cppl" explain "--cppl-obligation=$proposition" -std=c++20 user.cpp --cppl-import-interface=provider.cppli > explained
grep -Fq "obligation $proposition: PROVEN" explained || fail "no report on 'image_doubled'" explained
if grep -Fq "states something else" explained; then
    fail "a note on a Law that is proven" explained
fi

# A third unit takes them from the interface of the second.
"$cppl" -std=c++20 -c user.cpp -o third.o --cppl-import-interface=user.cppli --cppl-emit-evidence=third.ev
proven third
diff <(grep -o '^PROVEN obligation [^ ]*' user.report) <(grep -o '^PROVEN obligation [^ ]*' third.report)

# The unit that proves the Laws states the same obligations with its own
# interface as without.
"$cppl" -std=c++20 -c provider.cpp -o again.o --cppl-import-interface=provider.cppli --cppl-emit-evidence=again.ev
proven again
diff <(grep -o '^PROVEN obligation [^ ]*' provider.report) <(grep -o '^PROVEN obligation [^ ]*' again.report)

# The Laws of <cppl/algebra.hpp> in a unit without the header and without their
# proofs: the header with the body of each proof taken out. The interface of a
# unit that includes the header holds every claim of them, and each is taken.
algebra=$root/stdlib/include/cppl/algebra.hpp
"$cppl" -std=c++20 -I"$root/stdlib/include" -c algebra_provider.cpp -o algebra_provider.o \
    --cppl-emit-interface=algebra.cppli --cppl-emit-evidence=algebra_provider.ev
proven algebra_provider
awk '$0 == "#pragma once" { next }
    $0 == "{" { body = 1; held = held ";"; next }
    body { if ($0 == "}") body = 0; next }
    { if (NR > 1) print held; held = $0 }
    END { print held }' "$algebra" > algebra_user.cpp
same "the Laws of the header" "$(grep -c '^law ' "$algebra")" "$(grep -c '^law ' algebra_user.cpp)"
grep -q '^{' "$algebra" && ! grep -q '^{' algebra_user.cpp || fail "the Laws of the header have their proofs"
"$cppl" -std=c++20 -c algebra_user.cpp -o algebra_user.o --cppl-import-interface=algebra.cppli \
    --cppl-emit-evidence=algebra_user.ev
proven algebra_user
all=$(grep -c '^PROVEN ' algebra_provider.report)
same "in the interface of the header" "$all" "$(grep -cE '^(law|also) ' algebra.cppli)"
same "from the interface of the header" "$all" "$(grep -c 'typed Law imported from algebra.cppli' algebra_user.ev)"
same "without the header" "$all" "$(grep -c '^PROVEN ' algebra_user.report)"

# The Laws of three headers have more evidence than an interface records. The
# Law of the unit is recorded with all that its proof names nevertheless. Each
# of the others is recorded or named as one that is left out, unless its sides
# are equal by definition, so that every unit proves it.
"$cppl" -std=c++20 -I"$root/stdlib/include" -c library_provider.cpp -o library.o \
    --cppl-emit-interface=library.cppli --cppl-emit-evidence=library_provider.ev 2> library_provider.err
proven library_provider
[ ! -s library_provider.err ] || fail "a warning on the Laws of headers" library_provider.err
grep -Fxq 'omits group_cancel_right' library.cppli || fail "the interface has room for every Law"
sed -nE "s/^PROVEN obligation .*: law proposition '([^']*)' at .*/\1/p" library_provider.report | sort -u > laws
{
    sed -nE 's/^(law [0-9a-f]*|also|omits) //p' library.cppli
    grep -o "15:law proposition [0-9]*:[^ ]* (at [^)]*) 21:definitional-equality" library_provider.ev |
        sed -E 's/^15:law proposition [0-9]*:([^ ]*) .*/\1/'
} | sort -u | diff laws - || fail "a Law is left out in silence"
"$cppl" -std=c++20 -c library_user.cpp -o library_user.o --cppl-import-interface=library.cppli \
    --cppl-emit-evidence=library_user.ev
proven library_user
same solutions_agree "$(claims solutions_agree library_provider.report)" "$(claims solutions_agree library_user.report)"

# A Law of the unit's own file that no interface has room for. The unit is
# verified, and a warning names the Law, which no other unit has with its proof.
bounds="an interface records at most 16384 claims of laws, with at most 16777216 bytes of evidence in all"
bounds="$bounds (SPEC.md SCHEMA-100)"
"$cppl" -std=c++20 -I"$root/stdlib/include" -c wide_provider.cpp -o wide.o --cppl-emit-interface=wide.cppli \
    2> wide_provider.err
warning="the verification interface leaves out the law 'bits_of_words': $bounds"
grep -Fxq "wide_provider.cpp:3:5: warning [verification-interface]: $warning" wide_provider.err ||
    fail "no warning on a Law that does not fit" wide_provider.err
same "warnings" 1 "$(grep -c 'warning' wide_provider.err)"
same "small_words in the interface" 1 "$(records small_words wide.cppli)"
same "bits_of_words in the interface" 0 "$(records bits_of_words wide.cppli)"
grep -Fxq 'omits bits_of_words' wide.cppli || fail "the interface does not name the Law that it leaves out"
# An interface names the Laws of the source file, recorded or not, and none of a
# header.
printf 'own %s\n' bits_of_words small_words | diff - <(grep '^own ' wide.cppli)
printf 'own %s\n' solutions_agree | diff - <(grep '^own ' library.cppli)

# refuse UNIT ERROR REASON [OPTION]...: the unit is refused with both texts and
# one error, and leaves no output behind.
refuse() {
    local unit=$1 error=$2 reason=$3
    shift 3
    if "$cppl" -std=c++20 -c "$unit.cpp" -o refused.o "$@" --cppl-emit-evidence=refused.ev 2> refused.err; then
        fail "$unit was accepted with '$*'"
    fi
    grep -Fq "error [kernel-rejection]: $error" refused.err || fail "$unit is refused otherwise" refused.err
    grep -Fq "$reason" refused.err || fail "$unit is refused for another reason" refused.err
    [ "$(grep -c ': error ' refused.err)" = 1 ] || fail "$unit has more than one error" refused.err
    test ! -e refused.o && test ! -e refused.ev
}
typed() {
    echo "mathematical declaration '$1': typed Law is not proven"
}
# Without the interface nothing proves them.
refuse user "$(typed strong)" "strong"
refuse library_user "$(typed solutions_agree)" "solutions_agree"

# What the interface does not state is not taken from it.
with=--cppl-import-interface=provider.cppli
other() {
    echo "the claim of '$1' in 'provider.cppli' states another proposition (SCHEMA-100)"
}
refuse changed_premise "$(typed image_of_image)" "$(other image_of_image)" "$with"
refuse stronger_conclusion "$(typed image_of_image)" "$(other image_of_image)" "$with"
refuse shared_claim "$(typed image_there_too)" "$(other image_there_too)" "$with"
refuse changed_definition "$(typed strong)" "$(other strong)" "$with"
refuse changed_domain "$(typed strong)" "$(other strong)" "$with"
refuse other_parameters "law 'widened' is not proven" "$(other widened)" "$with"
refuse hidden "$(typed strong)" "a Law in an unnamed namespace takes no claim from an interface (LAW-007)" "$with"
refuse other_name "$(typed course_of_values)" \
    "no imported interface holds a claim of 'course_of_values' (SCHEMA-100)" "$with"
refuse no_inverses "$(typed solutions_agree)" \
    "the claim of 'solutions_agree' in 'library.cppli' states another proposition (SCHEMA-100)" \
    --cppl-import-interface=library.cppli
# Three Laws that this unit states without a typed claim. A note says what the
# interface holds.
note() {
    echo "'provider.cppli' holds a claim of a mathematical law '$1', but this law states something else or is read as C++"
}
refuse changed_scalar "law 'scaled' is not proven" "$(note scaled)" "$with"
refuse changed_quantified "law 'scaled_by_each' is not proven" "$(note scaled_by_each)" "$with"
refuse read_as_cpp "law 'twice_wider' is not proven" "$(note twice_wider)" "$with"

# changed PROGRAM INTERFACE: that of provider.cpp with its records edited after
# it was written and its checksum made anew.
changed() {
    sed '$d' provider.cppli > original
    awk "$1" original > body
    if cmp -s original body; then
        fail "ineffective change: $1"
    fi
    if command -v sha256sum >/dev/null; then
        hash=$(sha256sum < body)
    else
        hash=$(shasum -a 256 < body)
    fi
    { cat body; echo "checksum ${hash%% *}"; } > "$2"
}

# The names of a claim only say for which Laws it is asked. The claims of
# 'strong' prove this Law of another name by what they state, and that of
# 'every_light' does not.
changed '{ print } /^law .* strong$/ { print "also course_of_values" }' renamed.cppli
"$cppl" -std=c++20 -c other_name.cpp -o renamed.o --cppl-import-interface=renamed.cppli --cppl-emit-evidence=renamed.ev
proven renamed
same course_of_values "$(records strong provider.cppli)" "$(claims course_of_values renamed.report)"
changed '{ print } /^law .* every_light$/ { print "also course_of_values" }' misnamed.cppli
refuse other_name "$(typed course_of_values)" \
    "the claim of 'course_of_values' in 'misnamed.cppli' states another proposition (SCHEMA-100)" \
    --cppl-import-interface=misnamed.cppli

# A Law that an interface leaves out proves nothing. The refusal names the Law,
# the interface, the bound and the rule, whether the unit reads the Law as a
# mathematical one, by a scalar certificate, through its concrete form or as C++.
left_out() {
    echo "'$2' leaves out the law '$1': $bounds"
}
refuse left_out "$(typed group_cancel_right)" "$(left_out group_cancel_right library.cppli)" \
    --cppl-import-interface=library.cppli
refuse other_words "law 'bits_of_words' is not proven" "$(left_out bits_of_words wide.cppli)" \
    --cppl-import-interface=wide.cppli
# An interface beside it that has room for the Law proves it.
"$cppl" -std=c++20 -c left_out.cpp -o held.o --cppl-import-interface=library.cppli \
    --cppl-import-interface=algebra.cppli --cppl-emit-evidence=held.ev
proven held
changed '/^(law|also|evidence|own) / { next } { print }
    END { print "omits scaled\nomits scaled_by_each\nomits strong\nomits twice_wider" }' full.cppli
full=--cppl-import-interface=full.cppli
refuse user "$(typed strong)" "$(left_out strong full.cppli)" "$full"
refuse changed_scalar "law 'scaled' is not proven" "$(left_out scaled full.cppli)" "$full"
refuse changed_quantified "law 'scaled_by_each' is not proven" "$(left_out scaled_by_each full.cppli)" "$full"
refuse read_as_cpp "law 'twice_wider' is not proven" "$(left_out twice_wider full.cppli)" "$full"
refuse hidden "$(typed strong)" "a Law in an unnamed namespace takes no claim from an interface (LAW-007)" "$full"

# The interface of a library has the bounds of one unit's. The Laws of the source
# files of its units come before those of the headers, so the order in which the
# command names the units changes nothing.
"$cppl" -std=c++20 -I"$root/stdlib/include" -c provider.cpp -o member.o --cppl-emit-interface=member.cppli
# library NAME UNIT...: a library of these units, and what its interface says of Laws.
library() {
    local name=$1 objects=() interfaces=() unit
    shift
    for unit in "$@"; do
        objects+=("$unit.o")
        interfaces+=("--cppl-import-interface=$unit.cppli")
    done
    "$cppl" --emit-static-lib "${objects[@]}" -o "lib$name.a" "${interfaces[@]}" "--cppl-emit-interface=$name.cppli" \
        2> "$name.err"
    grep -E '^(law|also|evidence|omits|own) ' "$name.cppli" > "$name.laws"
}
library first member wide library
library last library wide member
cmp first.laws last.laws || fail "the order of the units decides what the interface of a library records"
"$cppl" -std=c++20 -c user.cpp -o member_user.o --cppl-import-interface=last.cppli --cppl-emit-evidence=member_user.ev
proven member_user
diff <(grep -o '^PROVEN obligation [^ ]*' user.report) <(grep -o '^PROVEN obligation [^ ]*' member_user.report)
refuse left_out "$(typed group_cancel_right)" "$(left_out group_cancel_right last.cppli)" \
    --cppl-import-interface=last.cppli
# A Law of a source file that is left out brings a warning, one of a header none.
{
    echo "cppl: warning: $warning"
    echo "cppl: note: a unit that states such a law without a proof is refused unless it proves the law itself"
} | diff - last.err || fail "no warning on a Law of a source file"
library headers library member
grep -Fxq 'omits group_cancel_right' headers.cppli || fail "the interface of the library has room for every Law"
[ ! -s headers.err ] || fail "a warning on the Laws of headers" headers.err
"$cppl" --emit-static-lib -w wide.o -o libwide.a --cppl-import-interface=wide.cppli --cppl-emit-interface=silent.cppli \
    2> silent.err
grep -Fxq 'omits bits_of_words' silent.cppli && [ ! -s silent.err ] || fail "'-w' leaves a warning" silent.err

# damaged PROGRAM ERROR REASON: user.cpp is refused with an interface that was
# changed so.
damaged() {
    changed "$1" damaged.cppli
    refuse user "$2" "$3" --cppl-import-interface=damaged.cppli
}
# The automation proves this Law, but the interface is refused: its certificate is
# not the one which the record names, or its proposition, with a proof, not the
# one which the certificate reduces to.
light="mathematical declaration 'every_light'"
broken="the claim of 'every_light' in 'damaged.cppli' is damaged (SCHEMA-100)"
damaged '/^law .* every_light$/ { print; getline; sub(/\(cases%200\)/, "(cases%201)") } { print }' "$light" "$broken"
damaged '/^law .* every_light$/ { print; getline; gsub(/\(var%202\)/, "(var%201)") } { print }' "$light" "$broken"
# A claim that another one names is missing.
damaged '/^law .* image_exists$/ { getline; next } { print }' "$(typed image_of_image)" \
    "the claim of 'image_of_image' in 'damaged.cppli' names a claim that no imported interface holds (SCHEMA-100)"
# The kernel does not accept the proof.
damaged '/^law .* every_light$/ { print; getline; gsub(/\(hyp%200\)/, "(hyp%201)") } { print }' \
    "law 'every_light' is not proven" "the kernel did not accept the evidence"
