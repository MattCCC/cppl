#!/usr/bin/env bash
# Real M6 build-level verification, with independent plan and retained anchor.
set -euo pipefail
[[ $# == 5 ]] || exit 2
root=$1 cppl=$2 emitter=$3 checker=$4 work=$5
mkdir -p "$work/plan"
plan="$work/plan"; bundle="$work/bundle"
cat > "$plan/shared.hpp" <<'SOURCE'
inline unsigned shared_value() { return 7u; }
SOURCE
cat > "$plan/first.cpp" <<'SOURCE'
#include "shared.hpp"
pure unsigned add_zero(unsigned x) { return x + 0u; }
law identity(unsigned x) proves (add_zero(x) == x);
unsigned first() { return shared_value(); }
SOURCE
cat > "$plan/second.cpp" <<'SOURCE'
trusted law assumed_identity(unsigned x) proves (x == x);
law use_assumption(unsigned x) proves (x == x) { exact assumed_identity(x); }
int main() { return 0; }
SOURCE
cat > "$plan/plain.cpp" <<'SOURCE'
#include <vector>
unsigned plain() { return 1u; }
SOURCE
printf 'first\nsecond\nplain\n' > "$plan/units.list"
: > "$plan/link.args"
for id in first second plain; do printf '%s\0' "$plan/$id.cpp" -std=c++20 > "$plan/$id.args"; done
run="$root/tools/formal/replay-build.sh"
# A caller's scalar capture setting must not change the bundle format.
receipt=$(CPPL_CAPTURE_REFINEMENT=1 "$run" capture "$plan" "$bundle" "$cppl" "$emitter" "$checker")
[[ $receipt =~ ^[0-9a-f]{64}$ ]]
verify() { "$run" verify "$plan" "$bundle" "$cppl" "$emitter" "$checker" "$receipt"; }
verify > "$work/result"
grep -q '^BUILD-REPLAY COMPLETE 3$' "$work/result"
[[ $(grep -cx 'ERASURE-CERTIFIED' "$work/result") == 3 ]]
grep -qx 'CPPL-BUILD-REPLAY 5' "$bundle/manifest"
grep -q '^PROVEN ' "$work/result"
grep -q '^RELATIVE ' "$work/result"
grep -q '^TRUSTED ' "$work/result"
grep -q '^COMPLETE 0$' "$work/result"

# Exercise the independently extracted comparison, including the mandatory
# envelope and a different canonical claim list with otherwise valid proofs.
"$emitter" --with-inventory "$bundle/units/first/evidence.inventory" \
    "$bundle/units/first/evidence" > "$work/first.wire"
"$checker" --inventory "$work/first.wire" > "$work/first.reference"
grep -q '^PROVEN ' "$work/first.reference"
if "$checker" "$work/first.wire" > "$work/bad.out" 2> "$work/bad.err"; then exit 1; fi
[[ ! -s $work/bad.out ]]
"$emitter" "$bundle/units/first/evidence" > "$work/first.actual"
"$emitter" "$bundle/units/plain/evidence" > "$work/plain.wire"
{ printf '(ReplayInventoryDocument '; cat "$work/first.actual" "$work/plain.wire"; printf ')\n'; } \
    > "$work/mismatch.wire"
status=0
"$checker" --inventory "$work/mismatch.wire" > "$work/bad.out" || status=$?
[[ $status == 1 ]]
grep -qx 'REFUSED' "$work/bad.out"
if "$checker" --inventory "$work/first.actual" > "$work/bad.out" 2> "$work/bad.err"; then exit 1; fi
[[ ! -s $work/bad.out ]]
# Compare a substituted but valid canonical document against the original
# inventory before the manifest is consulted. Both tools must reject it.
for substitute in plain second; do
    status=0
    "$emitter" --describe-build-unit "$bundle/units/$substitute/evidence" \
        "$bundle/units/first/interface" "$bundle/units/first/object.o" \
        "$plan/first.cpp" "$cppl" "$bundle/units/first/evidence.inventory" \
        > "$work/preseal.out" 2> "$work/preseal.err" || status=$?
    [[ $status != 0 && ! -s $work/preseal.out ]]
done
reject() {
    if verify > "$work/bad.out" 2> "$work/bad.err"; then echo "M6 accepted mutation $1" >&2; exit 1; fi
    [[ ! -s $work/bad.out ]] || { echo 'partial successful build result leaked' >&2; exit 1; }
}
change() {
    local file=$1 label=$2
    cp "$file" "$work/saved"
    printf '\nchanged\n' >> "$file"
    reject "$label"
    mv "$work/saved" "$file"
}
for kind in evidence evidence.inventory evidence.erasure evidence.source interface object.o args; do change "$bundle/units/first/$kind" "$kind"; done
mv "$bundle/units/first/evidence.erasure" "$work/saved-erasure"
reject missing-erasure
cp "$bundle/units/plain/evidence.erasure" "$bundle/units/first/evidence.erasure"
reject swapped-erasure
mv "$work/saved-erasure" "$bundle/units/first/evidence.erasure"
# Extra trailing whitespace leaves the decoded syntax unchanged. Its bytes
# are still a different source observation from the one sealed at capture.
cp "$bundle/units/first/evidence.source" "$work/source-original"
printf '\n' >> "$bundle/units/first/evidence.source"
reject changed-source-encoding
mv "$work/source-original" "$bundle/units/first/evidence.source"
mv "$bundle/units/first/evidence.source" "$work/saved-source"
reject missing-source-syntax
cp "$bundle/units/plain/evidence.source" "$bundle/units/first/evidence.source"
reject swapped-source-syntax
mv "$work/saved-source" "$bundle/units/first/evidence.source"
change "$plan/shared.hpp" header
change "$plan/first.cpp" source
change "$plan/first.args" plan-arguments
change "$bundle/manifest" manifest
change "$bundle/program" linked-output
change "$plan/link.args" link-arguments
# An independently recorded inventory is also mandatory.
mv "$bundle/units/first/evidence.inventory" "$work/saved-inventory"
reject missing-inventory
mv "$work/saved-inventory" "$bundle/units/first/evidence.inventory"
# A valid but empty document is a particularly important attack: every
# supplied proof still holds vacuously, but the trusted anchor must reject it.
cp "$bundle/units/first/evidence" "$work/saved"
cp "$bundle/units/plain/evidence" "$bundle/units/first/evidence"
reject omitted-claims
mv "$work/saved" "$bundle/units/first/evidence"
# Valid proof document substitution between translation units.
cp "$bundle/units/first/evidence" "$work/saved"
cp "$bundle/units/second/evidence" "$bundle/units/first/evidence"
reject swapped-evidence
mv "$work/saved" "$bundle/units/first/evidence"
mv "$bundle/units/first" "$work/missing"
reject missing-unit
mv "$work/missing" "$bundle/units/first"
mkdir "$bundle/units/extra"; reject extra-unit; rmdir "$bundle/units/extra"
cp "$plan/units.list" "$work/saved"
printf 'second\nfirst\nplain\n' > "$plan/units.list"; reject reordered-plan
printf 'first\nfirst\nplain\n' > "$plan/units.list"; reject duplicate-plan
printf 'first\nplain\n' > "$plan/units.list"; reject shortened-plan
mv "$work/saved" "$plan/units.list"
# A replacement manifest plus a forged self-declared hash is not a trusted
# receipt. The verifier takes the original digest out of band.
if "$run" verify "$plan" "$bundle" "$cppl" "$emitter" "$checker" "$(printf '%064d' 0)" > "$work/bad.out"; then exit 1; fi
[[ ! -s $work/bad.out ]]
# A failed or interrupted capture cannot publish a manifest.
cat > "$plan/refused.cpp" <<'SOURCE'
law impossible(unsigned x) proves (x == x + 1u);
SOURCE
printf 'first\nrefused\n' > "$plan/units.list"
printf '%s\0' "$plan/refused.cpp" -std=c++20 > "$plan/refused.args"
if "$run" capture "$plan" "$work/failed" "$cppl" "$emitter" "$checker" > "$work/bad.out"; then exit 1; fi
[[ ! -s $work/bad.out && ! -e $work/failed/manifest ]]
printf 'first\nsecond\nplain\n' > "$plan/units.list"
verify > "$work/result"
cat "$work/result"
