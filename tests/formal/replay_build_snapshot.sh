#!/usr/bin/env bash
# Transaction boundary regression. Fake tools exercise the wrapper only;
# this is not a test of the extracted proof checker or compiler.
set -euo pipefail
root=$(cd "$(dirname "$0")/../.." && pwd -P)
runner="$root/tools/formal/replay-build.sh"
work=$(mktemp -d "${TMPDIR:-/tmp}/cppl-replay-snapshot.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
export TEST_ROOT="$work"
mkdir "$work/plan" "$work/bin"
printf 'first\nsecond\n' > "$work/plan/units.list"
printf 'source one\n' > "$work/first.cpp"
printf 'source two\n' > "$work/second.cpp"
printf 'header\n' > "$work/shared.hpp"
printf '%s\0' "$work/first.cpp" > "$work/plan/first.args"
printf '%s\0' "$work/second.cpp" 'cppl-import-unit:first' > "$work/plan/second.args"
: > "$work/plan/link.args"
cat > "$work/bin/compiler" <<'TOOL'
#!/usr/bin/env bash
set -euo pipefail
out='' evidence='' interface=''
while (($#)); do
    case "$1" in
        -o) out=$2; shift ;;
        --cppl-emit-evidence=*) evidence=${1#*=} ;;
        --cppl-emit-interface=*) interface=${1#*=} ;;
    esac
    shift
done
[[ -n $out ]]
printf 'object\n' > "$out"
if [[ ${TEST_MUTATE_PREVIOUS:-0} == 1 && $out == */second/object.o ]]; then
    printf 'changed\n' >> "${out%/second/object.o}/first/object.o"
fi
if [[ ${TEST_MUTATE_LINK:-0} == 1 && -z $evidence ]]; then
    printf 'changed\n' >> "${out%/program}/units/first/object.o"
fi
if [[ -n $evidence ]]; then
    printf 'evidence\n' > "$evidence"
    printf 'inventory\n' > "$evidence.inventory"
    printf 'projection\n' > "$evidence.erasure"
    printf 'source\n' > "$evidence.source"
    printf 'interface\n' > "$interface"
    if [[ ${TEST_MUTATE_PLAN:-0} == 1 ]]; then
        printf 'changed\n' > "$TEST_ROOT/plan/units.list"
    fi
fi
TOOL
cat > "$work/bin/emitter" <<'TOOL'
#!/usr/bin/env bash
set -euo pipefail
printf 'called\n' >> "$TEST_ROOT/emitter.calls"
if [[ $1 == --describe-build-unit ]]; then
    [[ $(cat "$TEST_ROOT/shared.hpp") == header ]] || exit 1
    printf 'COUNTS 1 1 0 0\nSOURCES 1\nPROVEN 0\nCOMPLETE 1\n'
else
    doc='(ReplayDocument x x (L) (L'
    for ((i=0;i<${TEST_WIRE_COUNT:-1};i++)); do
        doc+=' (ReplayObligation x (L) PFalse (Assumption x74))'
    done
    doc+='))'
    if [[ $1 == --with-inventory ]]; then
        printf '(ReplayInventoryDocument %s\n%s\n)\n' "$doc" "$doc"
    else
        printf '%s\n' "$doc"
    fi
fi
TOOL
cat > "$work/bin/checker" <<'TOOL'
#!/usr/bin/env bash
set -euo pipefail
if [[ ${TEST_MUTATE_ARTIFACT:-0} == 1 ]]; then
    printf 'changed\n' >> "$TEST_ROOT/bundle/units/first/object.o"
fi
if [[ ${TEST_MUTATE_DEPENDENCY:-0} == 1 ]]; then
    printf 'called\n' >> "$TEST_ROOT/checker.calls"
    if [[ $(wc -l < "$TEST_ROOT/checker.calls") -eq 2 ]]; then
        printf 'changed\n' > "$TEST_ROOT/shared.hpp"
    fi
fi
printf 'PROVEN 0\nCOMPLETE 1\n'
TOOL
cat > "$work/bin/cppl-refinement-checker" <<'TOOL'
#!/usr/bin/env bash
set -euo pipefail
[[ $1 == --erasure-program && $(cat "$2") == projection && $(cat "$4") == source ]]
echo ERASURE-CERTIFIED
TOOL
chmod +x "$work/bin/"*
tools=("$work/bin/compiler" "$work/bin/emitter" "$work/bin/checker")
receipt=$(bash "$runner" capture "$work/plan" "$work/bundle" "${tools[@]}" 2> "$work/log")
[[ $receipt =~ ^[0-9a-f]{64}$ ]]
verify() { bash "$runner" verify "$work/plan" "$work/bundle" "${tools[@]}" "$receipt"; }
verify > "$work/report"
grep -qx 'BUILD-REPLAY COMPLETE 2' "$work/report"
# IDs are opaque. Both decimal and exponent spellings can compare equal
# under awk's numeric coercion even though they name distinct planned units.
mkdir "$work/number-plan"
printf '1\n01\n1e0\n' > "$work/number-plan/units.list"
for id in 1 01 1e0; do
    printf '%s\0' "$work/first.cpp" > "$work/number-plan/$id.args"
done
numeric=( "$work/number-plan" "$work/number-bundle" "${tools[@]}" )
anchor=$(bash "$runner" capture "${numeric[@]}" 2> "$work/log")
bash "$runner" verify "${numeric[@]}" "$anchor" > "$work/report"
printf 'UNIT 1\nUNIT 01\nUNIT 1e0\n' > "$work/expected"
grep '^UNIT ' "$work/report" | cmp -s - "$work/expected"
grep -qx 'BUILD-REPLAY COMPLETE 3' "$work/report"
for id in 1 01 1e0; do
    file="$work/number-bundle/units/$id/object.o"
    cp "$file" "$work/original"
    printf 'changed\n' >> "$file"
    if bash "$runner" verify "${numeric[@]}" "$anchor" > "$work/report" 2> "$work/log"; then exit 1; fi
    grep -Fxq "replay-build: artifact bytes differ: $id" "$work/log"
    [[ ! -s $work/report ]]
    mv "$work/original" "$file"
done
refuse_before_emitter() {
    local expected=$1
    : > "$work/emitter.calls"
    if verify > "$work/report" 2> "$work/log"; then echo 'unexpected replay success' >&2; exit 1; fi
    grep -Fq "$expected" "$work/log"
    [[ ! -s $work/emitter.calls ]]
    ! grep -q 'BUILD-REPLAY COMPLETE' "$work/report" || { echo "an incomplete replay is reported complete" >&2; exit 1; }
}
# Extra hidden root entry.
: > "$work/bundle/.unexpected"
refuse_before_emitter 'unexpected files in bundle root'
rm "$work/bundle/.unexpected"
# Corruption of the LAST unit must be detected before even the first emitter call.
cp "$work/bundle/units/second/object.o" "$work/saved"
printf 'wrong\n' >> "$work/bundle/units/second/object.o"
refuse_before_emitter 'artifact bytes differ: second'
mv "$work/saved" "$work/bundle/units/second/object.o"
cp "$work/bin/cppl-refinement-checker" "$work/real-checker"
printf '\n# changed\n' >> "$work/bin/cppl-refinement-checker"
refuse_before_emitter 'erasure checker identity differs'
mv "$work/real-checker" "$work/bin/cppl-refinement-checker"
# Linked executable bytes must also be authenticated before replay.
cp "$work/bundle/program" "$work/saved"
printf 'wrong\n' >> "$work/bundle/program"
refuse_before_emitter 'link artifact bytes differ'
mv "$work/saved" "$work/bundle/program"
# Persistent changes during replay must not publish success.
cp "$work/bundle/units/first/object.o" "$work/saved"
if TEST_MUTATE_ARTIFACT=1 verify > "$work/report" 2> "$work/log"; then exit 1; fi
! grep -q 'BUILD-REPLAY COMPLETE' "$work/report" || { echo "an incomplete replay is reported complete" >&2; exit 1; }
mv "$work/saved" "$work/bundle/units/first/object.o"
verify > "$work/report"
grep -qx 'BUILD-REPLAY COMPLETE 2' "$work/report"
# A dependency of an earlier unit changes after the last proof check.
: > "$work/checker.calls"
if TEST_MUTATE_DEPENDENCY=1 verify > "$work/report" 2> "$work/log"; then exit 1; fi
grep -Fq 'binding changed during transaction' "$work/log"
! grep -q 'BUILD-REPLAY COMPLETE' "$work/report" || { echo "an incomplete replay is reported complete" >&2; exit 1; }
printf 'header\n' > "$work/shared.hpp"
verify > "$work/report"
grep -qx 'BUILD-REPLAY COMPLETE 2' "$work/report"
# A later compiler/linker must not be able to replace a previously compiled
# unit before the complete artifact snapshot is first taken.
for mutation in TEST_MUTATE_PREVIOUS TEST_MUTATE_LINK; do
    target="$work/changed-$mutation"
    if env "$mutation=1" bash "$runner" capture "$work/plan" "$target" "${tools[@]}" > "$work/report" 2> "$work/log"; then
        echo "unexpected capture success: $mutation" >&2; exit 1
    fi
    grep -Fq 'compiled unit changed: first' "$work/log"
    [[ ! -e $target/manifest && ! -s $work/report ]]
done
# A compiler which changes the explicit plan cannot seal a new bundle.
if TEST_MUTATE_PLAN=1 bash "$runner" capture "$work/plan" "$work/changed-bundle" "${tools[@]}" > "$work/report" 2> "$work/log"; then exit 1; fi
grep -Fq 'plan, source or tool changed during transaction' "$work/log"
[[ ! -e $work/changed-bundle/manifest && ! -s $work/report ]]
printf 'replay build snapshot regression passed\n'

# The transport must never publish an incomplete or contradictory report,
# even when a checker process returns a nominal success/rejection code.
cat > "$work/bin/report-checker" <<'TOOL'
#!/bin/sh
printf '%s' "$REPORT"
exit "$REPORT_EXIT"
TOOL
chmod +x "$work/bin/report-checker"
run_report() {
    local expected=$1 report=$2 code=$3 actual=0
    shift 3
    TEST_WIRE_COUNT="${TEST_WIRE_COUNT:-1}" REPORT="$report" REPORT_EXIT="$code" bash "$root/tools/formal/replay.sh" \
        "$work/bundle/units/first/evidence" "$work/bin/emitter" "$work/bin/report-checker" "$@" \
        > "$work/transport.out" 2> "$work/transport.err" || actual=$?
    [[ $actual == "$expected" ]]
    if [[ $expected == 2 ]]; then [[ ! -s $work/transport.out ]];
    else printf '%s' "$report" > "$work/transport.expected"; cmp -s "$work/transport.expected" "$work/transport.out"; fi
}
run_report 0 $'PROVEN 0\nCOMPLETE 1\n' 0
TEST_WIRE_COUNT=2 run_report 0 $'RELATIVE 0 "premise with spaces"\nTRUSTED 1 "assumption"\nCOMPLETE 2\n' 0
TEST_WIRE_COUNT=0 run_report 0 $'COMPLETE 0\n' 0
run_report 2 $'COMPLETE 0\n' 0
TEST_WIRE_COUNT=2 run_report 2 $'PROVEN 0\nCOMPLETE 1\n' 0
run_report 1 $'REFUSED\n' 1
run_report 1 $'REJECTED 0\nCOMPLETE 1\n' 1
run_report 2 '' 0
run_report 2 $'PROVEN 0\n' 0
run_report 2 $'PROVEN 1\nCOMPLETE 1\n' 0
run_report 2 $'PROVEN 0\nPROVEN 0\nCOMPLETE 2\n' 0
run_report 2 $'PROVEN 0\nCOMPLETE 2\n' 0
run_report 2 $'PROVEN 0\nCOMPLETE 1\nCOMPLETE 1\n' 0
run_report 2 $'PROVEN 0\nCOMPLETE 1\n' 1
run_report 2 $'REJECTED 0\nCOMPLETE 1\n' 0
run_report 2 $'REFUSED\n' 0
run_report 2 $'REFUSED\nCOMPLETE 0\n' 1
run_report 2 $'PROVEN 0\nCOMPLETE 1\n' 2
run_report 2 $'RELATIVE 0\nCOMPLETE 1\n' 0
run_report 2 $'TRUSTED 0 unquoted\nCOMPLETE 1\n' 0
run_report 2 $'REJECTED 0\nCOMPLETE 1\n' 1 "$work/bundle/units/first/evidence.inventory"
run_report 1 $'REFUSED\n' 1 "$work/bundle/units/first/evidence.inventory"
run_report 0 $'PROVEN 0\nCOMPLETE 1\n' 0 "$work/bundle/units/first/evidence.inventory"
run_report 2 $'COMPLETE 0' 0
run_report 2 $'TRUSTED 0 "one" "two"\nCOMPLETE 1\n' 0
run_report 2 $'RELATIVE 0 ""\nCOMPLETE 1\n' 0
run_report 2 $'RELATIVE 0 "bad\\q"\nCOMPLETE 1\n' 0
run_report 2 $'RELATIVE 0 "bad\\999"\nCOMPLETE 1\n' 0
run_report 0 $'RELATIVE 0 "a\\n" "b\\034"\nCOMPLETE 1\n' 0

# A replay wrapper or report validator is part of the anchored protocol.
printf 'first\nsecond\n' > "$work/plan/units.list"
# Work on a private copy: the checkout must never be mutated by this test.
copy="$work/protocol-copy/tools/formal"
mkdir -p "$copy"
cp "$root/tools/formal/replay-build.sh" "$root/tools/formal/replay.sh" \
   "$root/tools/formal/replay-report-check.awk" "$root/tools/formal/replay-names.awk" "$copy/"
chmod +x "$copy/replay-build.sh" "$copy/replay.sh"
bash "$copy/replay-build.sh" verify "$work/plan" "$work/bundle" "${tools[@]}" "$receipt" > "$work/report"
grep -qx 'BUILD-REPLAY COMPLETE 2' "$work/report"
printf '\n# protocol mutation\n' >> "$copy/replay-names.awk"
: > "$work/emitter.calls"
if bash "$copy/replay-build.sh" verify "$work/plan" "$work/bundle" "${tools[@]}" "$receipt" > "$work/report" 2> "$work/log"; then
    echo 'modified name protocol accepted' >&2; exit 1
fi
grep -Fq 'replay protocol identity differs' "$work/log"
[[ ! -s $work/emitter.calls && ! -s $work/report ]]
cp "$root/tools/formal/replay-names.awk" "$copy/"
printf '\n# protocol mutation\n' >> "$copy/replay-report-check.awk"
: > "$work/emitter.calls"
if bash "$copy/replay-build.sh" verify "$work/plan" "$work/bundle" "${tools[@]}" "$receipt" > "$work/report" 2> "$work/log"; then
    echo 'modified report protocol accepted' >&2; exit 1
fi
grep -Fq 'replay protocol identity differs' "$work/log"
[[ ! -s $work/emitter.calls && ! -s $work/report ]]
