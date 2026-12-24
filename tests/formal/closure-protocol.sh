#!/usr/bin/env bash
# Test only the shell build/capture protocol with deliberately small fake
# processes. The real compiler/extraction gates are separate CTest tests.
set -euo pipefail
[[ $# == 2 ]] || exit 2
root=$1 work=$2
mkdir -p "$work/mock"
work=$(cd "$work" && pwd -P)
cat > "$work/mock/compiler" <<'MOCK'
#!/usr/bin/env bash
set -euo pipefail
src='' out='' evidence='' iface=''
while (( $# )); do
    case $1 in
        -c) src=$2; shift ;;
        -o) out=$2; shift ;;
        --cppl-emit-evidence=*) evidence=${1#*=} ;;
        --cppl-emit-interface=*) iface=${1#*=} ;;
    esac
    shift
done
[[ -n $out ]]
if [[ -z $src ]]; then printf 'linked output\n' > "$out"; exit 0; fi
case "$src" in */refused.cpp) exit 1 ;; esac
hash() { if command -v sha256sum >/dev/null; then sha256sum < "$1"; else shasum -a 256 < "$1"; fi | cut -d' ' -f1; }
printf 'object of %s\n' "$src" > "$out"
case "$src" in
    */first.cpp) printf 'PROVEN 0\nCOMPLETE 1\n' > "$evidence" ;;
    */second.cpp) printf 'RELATIVE 0 "assumption"\nTRUSTED 1 "assumption"\nCOMPLETE 2\n' > "$evidence" ;;
    *) printf 'COMPLETE 0\n' > "$evidence" ;;
esac
[[ ${CPPL_REPLAY_BUILD_INVENTORY:-} == 1 ]]
cp "$evidence" "$evidence.inventory"
[[ ${CPPL_REPLAY_BUILD_ERASURE:-} == 1 ]]
printf '%s\n' "$src" > "$evidence.erasure"
printf 'source of %s\n' "$src" > "$evidence.source"
case "${CPPL_PROTOCOL_INVENTORY:-}" in
    omit) printf "COMPLETE 0\n" > "$evidence" ;;
    replace) printf "PROVEN 0\nCOMPLETE 1\n" > "$evidence" ;;
    missing) rm "$evidence.inventory" ;;
esac
header=-
if [[ $src == */first.cpp ]]; then header=$(hash "${src%/*}/shared.hpp"); fi
printf '%s\n' "$(hash "$0")" "$(hash "$out")" "$(hash "$src")" "$header" > "$iface"
MOCK
cat > "$work/mock/emitter" <<'MOCK'
#!/usr/bin/env bash
set -euo pipefail
hash() { if command -v sha256sum >/dev/null; then sha256sum < "$1"; else shasum -a 256 < "$1"; fi | cut -d' ' -f1; }
if [[ $1 == --describe-build-unit ]]; then
    [[ $# == 7 ]]
    cmp -s "$2" "$7"
    { read -r compiler; read -r object; read -r source; read -r header; ! read -r extra; } < "$3"
    [[ $compiler == "$(hash "$6")" && $object == "$(hash "$4")" && $source == "$(hash "$5")" ]]
    if [[ $header != - ]]; then [[ $header == "$(hash "${5%/*}/shared.hpp")" ]]; fi
    awk '/^PROVEN /{p++} /^RELATIVE /{r++} /^TRUSTED /{t++} /^COMPLETE /{n=$2} END{print "COUNTS",n+0,p+0,r+0,t+0; print "SOURCES 1"}' "$2"
    cat "$2"
else
    bound=0
    if [[ $# == 3 && $1 == --with-inventory ]]; then
        cmp -s "$2" "$3"; bound=1; shift 2
    fi
    [[ $# == 1 ]]
    bytes=$(od -An -v -tx1 "$1" | tr -d ' \n')
    doc="(ReplayDocument x$bytes x (L) (L"
    count=$(awk '/^COMPLETE /{print $2}' "$1")
    for ((i=0;i<count;i++)); do doc+=" (ReplayObligation x$(printf '%02x' "$i") (L) PFalse (Assumption x74))"; done
    doc+='))'
    if (( bound )); then printf '(ReplayInventoryDocument %s\n%s\n)\n' "$doc" "$doc"
    else printf '%s\n' "$doc"; fi
fi
MOCK
cat > "$work/mock/checker" <<'MOCK'
#!/usr/bin/env bash
set -euo pipefail
if [[ $# == 2 && $1 == --test-cases ]]; then shift; fi
bound=0
if [[ $# == 2 && $1 == --inventory ]]; then bound=1; shift; fi
[[ $# == 1 ]]
# Framed transport contains the fake report as a hex token. This is only
# a fixture codec, not the extracted checker or its typed wire parser.
if (( bound )); then
    { IFS= read -r first; IFS= read -r actual; IFS= read -r close; ! IFS= read -r extra; } < "$1" || exit 2
    [[ $first == '(ReplayInventoryDocument '* && $close == ')' ]] || exit 2
    [[ ${first#'(ReplayInventoryDocument '} == "$actual" ]] || { echo REFUSED; exit 1; }
    doc=$actual
elif grep -q '^(' "$1"; then
    IFS= read -r doc < "$1"
    [[ $doc == '(ReplayDocument '* ]] || exit 2
else
    doc=''
fi
if [[ -n $doc ]]; then
    bytes=${doc#'(ReplayDocument x'}; bytes=${bytes%% *}
    [[ $bytes =~ ^([0-9a-f]{2})+$ ]] || exit 2
    report=$(mktemp)
    trap 'rm -f "$report"' EXIT
    printf '%b' "$(printf '%s' "$bytes" | sed 's/../\\x&/g')" > "$report"
    set -- "$report"
fi
if [[ -n ${CPPL_PROTOCOL_ADD_RECORD:-} ]]; then mkdir -p "$CPPL_PROTOCOL_ADD_RECORD"; fi
if [[ -n ${CPPL_PROTOCOL_MOVE_RECORD:-} && -d $CPPL_PROTOCOL_MOVE_RECORD ]]; then
    mv "$CPPL_PROTOCOL_MOVE_RECORD" "$CPPL_PROTOCOL_MOVE_RECORD-renamed"
fi
case "${CPPL_PROTOCOL_CORRUPT:-}" in
    relative) sed 's/^RELATIVE 0 "assumption"$/RELATIVE 0 "another"/' "$1" ;;
    trusted) sed 's/^TRUSTED 1 "assumption"$/TRUSTED 1 "another"/' "$1" ;;
    order) sed -e 's/^RELATIVE 0 "assumption"$/TRUSTED 0 "assumption"/' -e 's/^TRUSTED 1 "assumption"$/RELATIVE 1 "assumption"/' "$1" ;;
    *) cat "$1" ;;
esac
if grep -q '^REJECTED ' "$1"; then exit 1; fi
MOCK
cat > "$work/mock/cppl-refinement-checker" <<'MOCK'
#!/usr/bin/env bash
set -euo pipefail
[[ $# == 4 && $1 == --erasure-program && $(cat "$2") == "$3" && $(cat "$4") == "source of $3" ]]
case ${CPPL_PROTOCOL_ERASURE:-} in
    fail) echo ERASURE-CERTIFIED; exit 1 ;;
    empty) exit 0 ;;
    extra) echo ERASURE-CERTIFIED ;;
    byte_only) echo ERASURE-MATCH; exit 0 ;;
esac
echo ERASURE-CERTIFIED
MOCK
chmod +x "$work/mock/"*
compiler="$work/mock/compiler"; emitter="$work/mock/emitter"; checker="$work/mock/checker"
# Run the real orchestrator's positive and adversarial plan cases, not a
# separate reimplementation of the shell logic.
bash "$root/tests/formal/build-replay.sh" "$root" "$compiler" "$emitter" "$checker" "$work/build"
for corruption in fail empty extra byte_only; do
    if CPPL_PROTOCOL_ERASURE="$corruption" "$root/tools/formal/replay-build.sh" capture \
        "$work/build/plan" "$work/erasure-$corruption" "$compiler" "$emitter" "$checker" \
        > "$work/bad-erasure.out" 2> "$work/bad-erasure.err"; then exit 1; fi
    [[ ! -s $work/bad-erasure.out && ! -e $work/erasure-$corruption/manifest ]]
done
for corruption in omit replace missing; do
    if CPPL_PROTOCOL_INVENTORY="$corruption" "$root/tools/formal/replay-build.sh" capture \
        "$work/build/plan" "$work/initial-$corruption" "$compiler" "$emitter" "$checker" \
        > "$work/bad-inventory.out" 2> "$work/bad-inventory.err"; then
        echo "initial capture sealed mismatched inventory: $corruption" >&2; exit 1
    fi
    [[ ! -s $work/bad-inventory.out && ! -e $work/initial-$corruption/manifest ]]
done
manifest_digest() {
    if command -v sha256sum >/dev/null; then
        sha256sum < "$1"
    else
        shasum -a 256 < "$1"
    fi | cut -d' ' -f1
}
receipt=$(manifest_digest "$work/build/bundle/manifest")
# Even with a matching receipt and intact unit rows, the complete manifest
# must be exactly the one reconstructed from the plan and artifacts.
cp -R "$work/build/bundle" "$work/trailing"
printf '\n' >> "$work/trailing/manifest"
if "$root/tools/formal/replay-build.sh" verify "$work/build/plan" "$work/trailing" \
    "$compiler" "$emitter" "$checker" "$(manifest_digest "$work/trailing/manifest")" \
    > "$work/trailing.out" 2> "$work/trailing.err"; then
    echo "accepted noncanonical manifest with matching receipt" >&2
    exit 1
fi
[[ ! -s $work/trailing.out ]]
grep -Fq 'manifest, plan or artifact bytes differ' "$work/trailing.err"
for corruption in fail empty extra byte_only; do
    if CPPL_PROTOCOL_ERASURE="$corruption" "$root/tools/formal/replay-build.sh" verify \
        "$work/build/plan" "$work/build/bundle" "$compiler" "$emitter" "$checker" "$receipt" \
        > "$work/bad-erasure.out" 2> "$work/bad-erasure.err"; then exit 1; fi
    [[ ! -s $work/bad-erasure.out ]]
done
# With the same tool bytes and the same aggregate counts, a faulty checker
# must not be able to exchange trust identities or reorder verdict classes.
for mode in relative trusted order; do
    if CPPL_PROTOCOL_CORRUPT="$mode" "$root/tools/formal/replay-build.sh" verify \
        "$work/build/plan" "$work/build/bundle" "$compiler" "$emitter" "$checker" "$receipt" \
        > "$work/bad-result.out" 2> "$work/bad-result.err"; then
        echo "build replay accepted a changed judgment stream: $mode" >&2; exit 1
    fi
    [[ ! -s $work/bad-result.out ]]
    grep -q 'reference judgment sequence or premise identity differs' "$work/bad-result.err"
done
# An altered tool must be refused before its first instruction executes.
cat > "$work/mock/foreign" <<'MOCK'
#!/usr/bin/env bash
printf 'executed\n' > "$CPPL_PROTOCOL_TOOL_MARKER"
exit 0
MOCK
chmod +x "$work/mock/foreign"
export CPPL_PROTOCOL_TOOL_MARKER="$work/executed"
if "$root/tools/formal/replay-build.sh" verify "$work/build/plan" "$work/build/bundle" "$compiler" "$work/mock/foreign" "$checker" "$receipt" > "$work/bad-tool.out" 2>&1; then exit 1; fi
[[ ! -e $CPPL_PROTOCOL_TOOL_MARKER ]]
unset CPPL_PROTOCOL_TOOL_MARKER
records="$work/records"; mkdir -p "$records/call"
record="$records/call"; check="$root/tools/formal/check-capture.sh"
printf '4 2 1 1 0 0 1\n' > "$record/complete"
printf 'NATIVE PROVEN 0\nNATIVE REJECTED 1\nNATIVE TRUSTED 2 "assumption"\nNATIVE SKIPPED 3 "skipped"\n' > "$record/observations"
printf 'PROVEN 0\nREJECTED 1\nTRUSTED 2 "assumption"\nCOMPLETE 3\n' > "$record/batch-0.evidence"
printf 'PROVEN 0\nREJECTED 1\nTRUSTED 2 "assumption"\nCOMPLETE 3\n' > "$record/batch-0.expected"
"$emitter" "$record/batch-0.evidence" > "$work/fixture.wire"
awk -v expected=3 -f "$root/tools/formal/capture-inputs.awk" "$work/fixture.wire" > "$record/inputs"
"$check" "$records" "$emitter" "$checker" > "$work/ok"
grep -qx 'M5 COMPLETE calls=1 obligations=4 checked=2 trusted=1 no_candidate=1 written_checks=0 auxiliary_checks=0' "$work/ok"
# Uneven partitions include a call without any candidate. A single worker
# may legitimately see no candidate even when the entire run has many.
parallel=$(mktemp -d "$work/parallel.XXXXXXXX")
for name in b c d e; do cp -R "$record" "$parallel/$name"; done
mkdir "$parallel/a"
printf '1 0 0 1 0 0 0\n' > "$parallel/a/complete"
printf 'NATIVE SKIPPED 0 "nobody"\n' > "$parallel/a/observations"
: > "$parallel/a/inputs"
for jobs in 1 2 5 10; do
    "$check" "$parallel" "$emitter" "$checker" "$jobs" > "$work/parallel.out"
    grep -qx 'M5 COMPLETE calls=5 obligations=17 checked=8 trusted=4 no_candidate=5 written_checks=0 auxiliary_checks=0' "$work/parallel.out"
done
refuse_parallel() {
    if "$check" "$parallel" "$emitter" "$checker" "$1" > "$work/failed.out" 2> "$work/failed.err"; then
        echo "accepted invalid capture with $1 workers" >&2; exit 1
    fi
    [[ ! -s $work/failed.out ]]
}
for jobs in 0 01 -1 wrong; do refuse_parallel "$jobs"; done
: > "$parallel/d/batch-0.expected"
refuse_parallel 2
grep -q 'reference disagreement' "$work/failed.err"
cp "$record/batch-0.expected" "$parallel/d/batch-0.expected"
# Change an already replayed call, preserving the total number of calls.
CPPL_PROTOCOL_MOVE_RECORD="$parallel/a" refuse_parallel 1
grep -q 'capture set changed' "$work/failed.err"
CPPL_PROTOCOL_ADD_RECORD="$parallel/z" refuse_parallel 2
grep -q 'capture set changed' "$work/failed.err"
refuse() {
    if "$check" "$records" "$emitter" "$checker" > "$work/reject.out" 2> "$work/reject.err"; then
        echo "capture protocol accepted $1" >&2; exit 1
    fi
    [[ ! -s $work/reject.out ]]
}
cp "$record/complete" "$work/saved"
# An auxiliary judgment is counted independently from final obligations.
printf '4 2 1 1 0 1 1\n' > "$record/complete"
refuse missing-auxiliary
# Make the ledger and completion agree. Only the batch omits the last check.
cp "$record/observations" "$work/withheld.saved"
printf 'AUXILIARY PROVEN 4\n' >> "$record/observations"
refuse withheld-auxiliary
grep -Fq 'capture count mismatch:' "$work/reject.err"
mv "$work/withheld.saved" "$record/observations"
printf '4 2 1 1 0 0 1\n' > "$record/complete"
printf '4 1 1 2 0 0 1\n' > "$record/complete"; refuse missing-candidate
printf '4 2 1 0 0 0 1\n' > "$record/complete"; refuse wrong-accounting
printf '4 2 1 1 0 0 2\n' > "$record/complete"; refuse missing-batch
printf '4 2 1 1 0 0 1\nextra\n' > "$record/complete"; refuse trailing-completion
mv "$work/saved" "$record/complete"
cp "$record/observations" "$work/ledger.saved"
sed 's/NATIVE REJECTED 1/NATIVE PROVEN 1/' "$work/ledger.saved" > "$record/observations"
refuse ledger-verdict
sed 's/NATIVE REJECTED 1/WRITTEN REJECTED 1/' "$work/ledger.saved" > "$record/observations"
refuse ledger-phase
sed 's/NATIVE SKIPPED 3/NATIVE SKIPPED 2/' "$work/ledger.saved" > "$record/observations"
refuse ledger-ordinal
sed 's/"assumption"/"different"/' "$work/ledger.saved" > "$record/observations"
refuse ledger-premise-identity
rm "$record/observations"; refuse missing-ledger
mv "$work/ledger.saved" "$record/observations"
# Leave the observation and the replayed wire in agreement, but change the
# native expected premise. Counts and exit status stay exactly the same.
cp "$record/batch-0.expected" "$work/expected.saved"
sed 's/"assumption"/"different"/' "$work/expected.saved" > "$record/batch-0.expected"
refuse expected-premise-identity
grep -Fq 'reference disagreement:' "$work/reject.err"
mv "$work/expected.saved" "$record/batch-0.expected"
cp "$record/batch-0.evidence" "$work/saved"
printf 'PROVEN 0\nPROVEN 1\nTRUSTED 2 "assumption"\nCOMPLETE 3\n' > "$record/batch-0.evidence"; refuse disagreement
printf 'PROVEN 0\nREJECTED 1\nTRUSTED 2\nCOMPLETE 3\n' > "$record/batch-0.evidence"; refuse missing-trust-name
printf 'PROVEN 0\nREJECTED 1\nTRUSTED 2 "different"\nCOMPLETE 3\n' > "$record/batch-0.evidence"; refuse wrong-trust-name
printf 'PROVEN 0\n' > "$record/batch-0.evidence"; refuse partial-verdict
mv "$work/saved" "$record/batch-0.evidence"
mkdir "$records/incomplete"; refuse incomplete-record; rmdir "$records/incomplete"
touch "$record/extra"; refuse extra-artifact; rm "$record/extra"
# Private deep observations use the same status contract and must never
# coexist with a canonical batch or escape comparison.
mv "$record/batch-0.evidence" "$work/original.evidence"
cp "$work/fixture.wire" "$record/batch-0.wire"
"$check" "$records" "$emitter" "$checker" | { grep -q '^M5 COMPLETE ' && cat > /dev/null; }
cp "$record/batch-0.wire" "$work/saved"
printf 'PROVEN 0\n' > "$record/batch-0.wire"; refuse partial-private-verdict
mv "$work/saved" "$record/batch-0.wire"
# The mock checker ignores row identities: these all retain the same verdicts.
sed 's/ReplayObligation x00 /ReplayObligation xff /' "$work/fixture.wire" > "$record/batch-0.wire"
refuse equal-verdict-identity-substitution
sed 's/Assumption x74/Assumption x75/' "$work/fixture.wire" > "$record/batch-0.wire"
refuse equal-verdict-subject-substitution
sed 's/ReplayObligation x00 (L) PFalse (Assumption x74)/ReplayObligation x00 (L) PFalse (Some ERefl)/' "$work/fixture.wire" > "$record/batch-0.wire"
refuse equal-verdict-evidence-substitution
sed 's/ReplayObligation x00 (L) PFalse (Assumption x74)/ReplayObligation x00 (L) (PAll (TInt 8 false) PFalse) (Assumption x74)/' "$work/fixture.wire" > "$record/batch-0.wire"
refuse equal-verdict-goal-substitution
sed 's/ReplayObligation x00 (L)/ReplayObligation x00 (L (Pair x01 PFalse))/' "$work/fixture.wire" > "$record/batch-0.wire"
refuse equal-verdict-premise-substitution
sed 's/ReplayObligation x00 /ReplayObligation xff /;s/ReplayObligation x01 /ReplayObligation x00 /;s/ReplayObligation xff /ReplayObligation x01 /' "$work/fixture.wire" > "$record/batch-0.wire"
refuse equal-verdict-reordering
sed 's/ x (L) (L/ x01 (L) (L/' "$work/fixture.wire" > "$record/batch-0.wire"
refuse equal-verdict-context-substitution
cp "$work/fixture.wire" "$record/batch-0.wire"
cp "$record/inputs" "$work/inputs.saved"
rm "$record/inputs"; refuse missing-input-ledger
mv "$work/inputs.saved" "$record/inputs"
cp "$record/batch-0.wire" "$record/batch-0.evidence"; refuse ambiguous-batch
rm "$record/batch-0.evidence" "$record/batch-0.wire"
mv "$work/original.evidence" "$record/batch-0.evidence"
"$check" "$records" "$emitter" "$checker" | { grep -q '^M5 COMPLETE ' && cat > /dev/null; }
printf '%s\n' 'M5/M6 closure protocol: build mutations, verdict-stream and exact input-ledger refusals passed (mock processes only)'
