#!/usr/bin/env bash
# SPEC: TU-004, LAW-002, LAW-007
#
# A law proven in one translation unit and stated in another (Annex L.2): the
# proving unit's verification interface carries the evidence its kernel
# accepted, and the kernel of the unit stating the law checks it for the law as
# that unit states it. In c++17, c++20 and c++23:
#
#   - the proving unit records its law, and the same unit compiled twice writes
#     the same bytes;
#   - the other unit, which numbers its definitions otherwise and has no proof,
#     is refused without the interface and proven with it, resting on no other
#     unit, and records the law in its own interface for the next one.
#
# And the proof is not taken where one thing differs: a definition the law
# depends on, what the law states, the evidence itself, or a trusted law the
# proof rests on.
set -euo pipefail

CPPL="$1"
FIXTURES="$2"
WORK="$3"

# shellcheck source=../support/parallel.sh
source "$(dirname "$0")/../support/parallel.sh"

mkdir -p "$WORK"
run=$(mktemp -d "$WORK/law-exchange.XXXXXX")

fail() {
    echo "$1" >&2
    exit 1
}

sha256() {
    if command -v sha256sum > /dev/null 2>&1; then
        sha256sum | cut -d' ' -f1
    else
        shasum -a 256 | cut -d' ' -f1
    fi
}

# compile <name> <cppl arguments...>: the unit <name>.cpp verifies.
compile() {
    local name="$1"
    shift
    if ! "$CPPL" "-std=$standard" -c "$name.cpp" -o "$name.o" "$@" > "$name.out" 2> "$name.err"; then
        tail -30 "$name.err" >&2
        fail "refused what should verify: $name ($standard)"
    fi
}

# refuse <name> <law> <cppl arguments...>: the unit <name>.cpp fails because
# <law> is not proven, and leaves no object.
refuse() {
    local name="$1" law="$2"
    shift 2
    if "$CPPL" "-std=$standard" -c "$name.cpp" -o "refused-$name.o" "$@" > "$name.out" 2> "$name.err"; then
        fail "accepted what must be refused: $name ($standard)"
    fi
    [ ! -e "refused-$name.o" ] || fail "$name produced an object ($standard)"
    grep -Fq "law '$law' is not proven" "$name.err" ||
        { tail -30 "$name.err" >&2; fail "$name was refused, but not because '$law' is not proven ($standard)"; }
}

in_standard() {
    standard="$1"
    mkdir "$run/$standard"
    cp "$FIXTURES"/law_exchange/* "$run/$standard/"
    cd "$run/$standard"

    compile prover --cppl-emit-interface=prover.cppli
    [ "$(grep -c '^law ' prover.cppli)" = 1 ] || fail "prover recorded $(grep -c '^law ' prover.cppli) laws, not 1"
    grep -Eq '^law [0-9a-f]{64} constant_from_steps$' prover.cppli || fail "prover did not record its law"
    compile prover --cppl-emit-interface=prover-again.cppli
    cmp prover.cppli prover-again.cppli || fail "two compiles of prover wrote different interfaces ($standard)"

    # SPEC: LAW-002 -- stating a law proves nothing.
    refuse user constant_from_steps
    compile user --cppl-import-interface=prover.cppli --cppl-emit-interface=user.cppli --cppl-trust-report \
        --cppl-emit-evidence=user.evidence
    grep -Eq '^Laws proven: +2$' user.out || { cat user.out >&2; fail "user did not prove its two laws ($standard)"; }
    # How it was proven is stated, and no contract of another unit is relied on.
    grep -Fq "evidence recorded in 'prover.cppli'" user.evidence || fail "the evidence does not say where it is from"
    if grep -Eq '^relies ' user.cppli; then
        fail "a law its own kernel proved rests on another unit's record"
    fi
    # Both units state one law, so they record one identity of it.
    [ "$(grep '^law .* constant_from_steps$' user.cppli)" = "$(grep '^law ' prover.cppli)" ] ||
        fail "the two units identify the same law differently ($standard)"

    # SPEC: TU-004 -- one thing changed, and the evidence is none.
    refuse user_changed constant_from_steps --cppl-import-interface=prover.cppli
    refuse user_stronger constant_from_steps --cppl-import-interface=prover.cppli
    # The evidence edited and the checksum recomputed, as an edit that knows the
    # format leaves it: the kernel, not the checksum, refuses the proof.
    sed '$d' prover.cppli | sed '/^evidence /s/(refl)/(hyp%200)/' > edited.body
    sed '$d' prover.cppli > unedited.body
    if cmp -s edited.body unedited.body; then
        fail "the edit of the evidence changed nothing ($standard)"
    fi
    { cat edited.body; printf 'checksum %s\n' "$(sha256 < edited.body)"; } > edited.cppli
    refuse user constant_from_steps --cppl-import-interface=edited.cppli

    # A law proven only from a trusted law is offered to no other unit.
    compile relative --cppl-emit-interface=relative.cppli
    if grep -q '^law ' relative.cppli; then
        fail "a law resting on a trusted law was recorded ($standard)"
    fi
    refuse relative_user reads_seven --cppl-import-interface=relative.cppli
}

cases_begin "$run/cases"
for standard in c++17 c++20 c++23; do
    case_run in_standard "$standard"
done
cases_end

echo 'a law crosses units as evidence the importing kernel checks, and no other law is proven by it'
