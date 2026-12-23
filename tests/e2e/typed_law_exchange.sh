#!/usr/bin/env bash
# SPEC: SCHEMA-100 LAW-007 TU-004
# A unit states mathematical Laws of another one without their proofs. With the
# interface of that unit each of them is proven by the claims which the
# interface holds, issued again where the Law stands and checked again by the
# reader and the kernel; without it the unit is refused. A Law that states
# something else, in an unnamed namespace, under another name or as C++ takes
# nothing, and an interface that is damaged is refused.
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
    grep -c "^law [0-9a-f]* $1\$" "$2" || true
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
for law in strong image_of_image image_exists every_light twice_wider scaled scaled_by_each wider; do
    same "$law" "$(records "$law" provider.cppli)" "$(claims "$law" user.report)"
    taken=$((taken + $(records "$law" provider.cppli)))
done
[ "$(records strong provider.cppli)" -gt 3 ] || fail "the proof of 'strong' has no claims of its own"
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

# The Laws of a header fill an interface. That of the unit is recorded with all
# that its proof names nevertheless.
"$cppl" -std=c++20 -I"$root/stdlib/include" -c library_provider.cpp -o library_provider.o \
    --cppl-emit-interface=library.cppli --cppl-emit-evidence=library_provider.ev
proven library_provider
[ "$(grep -c '^law ' library.cppli)" -lt "$(grep -c '^PROVEN ' library_provider.report)" ] ||
    fail "the interface records every claim, which tests no choice"
"$cppl" -std=c++20 -c library_user.cpp -o library_user.o --cppl-import-interface=library.cppli \
    --cppl-emit-evidence=library_user.ev
proven library_user
same solutions_agree "$(claims solutions_agree library_provider.report)" "$(claims solutions_agree library_user.report)"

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

# An interface that was changed after it was written, with its checksum made
# anew: PROGRAM edits the records, and user.cpp is refused with TEXT.
damaged() {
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
    { cat body; echo "checksum ${hash%% *}"; } > damaged.cppli
    refuse user "$2" "$3" --cppl-import-interface=damaged.cppli
}
# The automation proves this Law, but the interface is refused: its certificate is
# not the one which the record names, or its proposition, with a proof, not the
# one which the certificate reduces to.
light="mathematical declaration 'every_light'"
broken="the claim of 'every_light' in 'damaged.cppli' is damaged (SCHEMA-100)"
damaged '/ every_light$/ { print; getline; sub(/\(cases%200\)/, "(cases%201)") } { print }' "$light" "$broken"
damaged '/ every_light$/ { print; getline; gsub(/\(var%202\)/, "(var%201)") } { print }' "$light" "$broken"
# A claim that another one names is missing.
damaged '/ image_exists$/ { getline; next } { print }' "$(typed image_of_image)" \
    "the claim of 'image_of_image' in 'damaged.cppli' names a claim that no imported interface holds (SCHEMA-100)"
# The kernel does not accept the proof.
damaged '/ every_light$/ { print; getline; gsub(/\(hyp%200\)/, "(hyp%201)") } { print }' \
    "law 'every_light' is not proven" "the kernel did not accept the evidence"
