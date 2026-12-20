#!/usr/bin/env bash
# SPEC: TU-004, LAW-002, LAW-003, LAW-007, TRUSTED-002
#
# A law proven in one translation unit and stated in another (Annex L.2): the
# proving unit's verification interface carries the evidence its kernel
# accepted, and the kernel of the unit stating the law checks it for the law as
# that unit states it. In c++17, c++20, c++23 and c++26:
#
#   - the proving unit records its law, and the same unit compiled twice writes
#     the same bytes;
#   - the other unit, which numbers its definitions otherwise and has no proof,
#     is refused without the interface and proven with it, resting on no other
#     unit, and records the law in its own interface for the next one.
#
# And the proof is not taken where one thing differs: a definition the law
# depends on, what the law states or the evidence itself.
#
# A proof that supposes trusted laws is taken only by a unit that states each of
# them itself, and every claim there names them: never where one is missing,
# assumes less under the same name, or was taken out of the interface.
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

# resealed <from> <to> <sed expression>: <to> is the interface <from> with its
# evidence edited and the checksum recomputed, as an edit that knows the format
# leaves it. What refuses it is the kernel, not the checksum.
resealed() {
    sed '$d' "$1" > "$2.unedited"
    sed "/^evidence /$3" "$2.unedited" > "$2.body"
    if cmp -s "$2.body" "$2.unedited"; then
        fail "the edit of the evidence in $1 changed nothing ($standard)"
    fi
    { cat "$2.body"; printf 'checksum %s\n' "$(sha256 < "$2.body")"; } > "$2"
}

# rests <report> <claim> <trusted law>...: the claim rests on these and no more.
rests() {
    local report="$1" claim="$2"
    shift 2
    awk -v claim="  $claim (" '
        index($0, claim) == 1 { inside = 1; next }
        !/^    / { inside = 0 }
        inside && /^    rests on / { print $3 }
    ' "$report" | sort > "$report.rests"
    if ! printf '%s\n' "$@" | sort | cmp -s - "$report.rests"; then
        cat "$report" >&2
        fail "'$claim' is not reported as resting on exactly: $* ($standard)"
    fi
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
    resealed prover.cppli edited.cppli 's/(refl)/(hyp%200)/'
    refuse user constant_from_steps --cppl-import-interface=edited.cppli
    # Both candidates have the same identity and no premises. Reject the
    # first at admission and continue to the second, even when a later
    # check would also catch the invalid proof on its own.
    compile user --cppl-import-interface=edited.cppli --cppl-import-interface=prover.cppli \
        --cppl-emit-evidence=second.evidence
    grep -Fq "evidence recorded in 'prover.cppli'" second.evidence ||
        fail "the valid proof after a rejected candidate was not used ($standard)"

    # SPEC: LAW-003 -- the law is named as evidence, and is some only with it.
    refuse user_names constant_from_steps
    compile user_names --cppl-import-interface=prover.cppli --cppl-trust-report
    grep -Eq '^Proof declarations proven: +1$' user_names.out ||
        { cat user_names.out >&2; fail "user_names did not prove its proof ($standard)"; }
    grep -Eq '^Trust-dependent claims: +0$' user_names.out || fail "user_names rests on a trusted law ($standard)"

    # SPEC: TRUSTED-002 -- the assumptions cross with the proof. A unit that does
    # not make them has no proof, and is told which one is missing.
    compile relative --cppl-emit-interface=relative.cppli
    [ "$(grep -c '^law ' relative.cppli)" = 2 ] || fail "relative did not record its two laws ($standard)"
    refuse relative_user reads_seven --cppl-import-interface=relative.cppli
    grep -Fq "the proof recorded in 'relative.cppli' rests on trusted law 'assumed_seven'" relative_user.err ||
        { cat relative_user.err >&2; fail "relative_user is not told the assumption it lacks ($standard)"; }
    # An unproved local law with the right name and statement cannot supply
    # the very assumption the imported proof would need to prove it.
    cat > circular.cpp <<'CPP'
#include "relative.hpp"
law assumed_seven(unsigned x) proves (reading(x) == 7u);
proof again(unsigned x) proves (assumed_seven(x)) { exact reads_seven(x); }
CPP
    refuse circular reads_seven --cppl-import-interface=relative.cppli
    grep -Fq "law 'reads_seven' is not proven, so proof 'again' has no evidence" circular.err ||
        fail "circular proof through the imported law was not refused ($standard)"
    refuse relative_altered reads_seven --cppl-import-interface=relative.cppli
    if grep -Fq "law 'steps_to_nine' is not proven" relative_altered.err; then
        fail "relative_altered was refused a law all of whose assumptions it states ($standard)"
    fi
    # One that makes them rests on each, as its own, directly and through what
    # names the law.
    refuse relative_trusting reads_seven
    compile relative_trusting --cppl-import-interface=relative.cppli --cppl-emit-interface=trusting.cppli \
        --cppl-trust-report --cppl-emit-evidence=trusting.evidence
    rests relative_trusting.out 'law reads_seven' assumed_seven
    rests relative_trusting.out 'law steps_to_nine' three_steps_to_nine nothing_is_added
    rests relative_trusting.out 'proof seven_again' assumed_seven
    # What it records in turn still holds them: the next unit is asked the same.
    refuse relative_user steps_to_nine --cppl-import-interface=trusting.cppli
    refuse relative_user reads_seven --cppl-import-interface=trusting.cppli
    # The assumptions taken out of the interface leave a proof of something else,
    # for a unit that makes them as for one that does not.
    resealed relative.cppli hidden.cppli 's/(premises%20(premise.*)%20(proof%20/(premises)%20(proof%20/'
    refuse relative_user reads_seven --cppl-import-interface=hidden.cppli
    refuse relative_trusting reads_seven --cppl-import-interface=hidden.cppli
}

cases_begin "$run/cases"
for standard in c++17 c++20 c++23 c++26; do
    case_run in_standard "$standard"
done
cases_end

echo 'a law crosses units as evidence the importing kernel checks, and no other law is proven by it'
