#!/usr/bin/env bash
# Independent framing and chronology checks. This is not a logical proof test.
set -euo pipefail
export LC_ALL=C
root=$(cd "$(dirname "$0")/../.." && pwd -P)
work=$(mktemp -d "${TMPDIR:-/tmp}/cppl-ledgers.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
inputs="$root/tools/formal/capture-inputs.awk"
observations="$root/tools/formal/capture-observations.awk"
refuse() { if "$@"; then echo "unexpected ledger acceptance: $*" >&2; exit 1; fi; }
ctx='(ReplayDocument x6b x63 (L) (L'
ctx2='(ReplayDocument x6b x64 (L) (L'
a='(ReplayObligation x61 (L) PFalse (Some ERefl))'
b='(ReplayObligation x62 (L) PFalse (Assumption x74))'
c='(ReplayObligation x63 (L) PFalse (Some (EHyp 0)))'
printf '%s %s))\n%s %s))\n%s %s))\n' "$ctx" "$a" "$ctx" "$b" "$ctx2" "$c" > "$work/wires"
printf 'C %s\nO %s\nO %s\nC %s\nO %s\n' "$ctx" "$a" "$b" "$ctx2" "$c" > "$work/expected"
awk -v expected=3 -f "$inputs" "$work/wires" > "$work/actual"
cmp -s "$work/expected" "$work/actual"
# Equal-verdict claim substitution and context substitution must change the
# input ledger even though a status-only comparison would pass.
sed 's/x61 /x65 /' "$work/wires" > "$work/mutation"
awk -v expected=3 -f "$inputs" "$work/mutation" > "$work/actual"
refuse cmp -s "$work/expected" "$work/actual"
sed 's/x64 /x66 /' "$work/wires" > "$work/mutation"
awk -v expected=3 -f "$inputs" "$work/mutation" > "$work/actual"
refuse cmp -s "$work/expected" "$work/actual"
# Missing/extra batches, malformed framing, and empty batches fail closed.
head -n 2 "$work/wires" > "$work/mutation"
refuse awk -v expected=3 -f "$inputs" "$work/mutation" > /dev/null
cat "$work/wires" "$work/wires" > "$work/mutation"
refuse awk -v expected=3 -f "$inputs" "$work/mutation" > /dev/null
printf '%s))\n' "$ctx" > "$work/mutation"
refuse awk -v expected=0 -f "$inputs" "$work/mutation" > /dev/null
printf '%s %s)))\n' "$ctx" "$a" > "$work/mutation"
refuse awk -v expected=1 -f "$inputs" "$work/mutation" > /dev/null

cat > "$work/observations" <<'EOF'
NATIVE PROVEN 0
NATIVE SKIPPED 1 "no-proof"
NATIVE TRUSTED 2 "assumption"
WRITTEN RELATIVE 3 "assumption"
AUXILIARY REJECTED 4
EOF
cat > "$work/statuses" <<'EOF'
PROVEN
TRUSTED "assumption"
RELATIVE "assumption"
REJECTED
EOF
observe() {
    awk -v all=3 -v candidates=1 -v trusted=1 -v skipped=1 -v standalone=1 -v auxiliary=1 \
        -f "$root/tools/formal/replay-names.awk" -f "$observations" "$1"
}
observe "$work/observations" > "$work/actual"
cmp -s "$work/statuses" "$work/actual"
for mutation in 's/WRITTEN/AUXILIARY/' 's/SKIPPED 1/SKIPPED 0/' 's/NATIVE TRUSTED/NATIVE PROVEN/' 's/AUXILIARY REJECTED 4/AUXILIARY RELATIVE 4 "assumption"/'; do
    sed "$mutation" "$work/observations" > "$work/mutation"
    refuse observe "$work/mutation" > /dev/null
done
# The skipped row contributes to accounting but never appears in the
# extracted report. Its diagnostic identity must be exactly one name.
replace_row() {
    { head -n "$(($1-1))" "$work/observations"; printf '%s\n' "$2"; tail -n "+$(($1+1))" "$work/observations"; } \
        > "$work/mutation"
}
replace_row 2 'NATIVE SKIPPED 1 "a \"quoted\" reason\n\\\255"'
observe "$work/mutation" > "$work/actual"
cmp -s "$work/statuses" "$work/actual"
for invalid in '""' '"a" "b"' '"x"garbage"y"' '"\256"' '"\q"' '"bad\"' '"a" ' '"a"  "b"'; do
    replace_row 2 "NATIVE SKIPPED 1 $invalid"
    refuse observe "$work/mutation" > /dev/null
done
replace_row 3 'NATIVE TRUSTED 2 "a" "b"'
refuse observe "$work/mutation" > /dev/null
replace_row 4 'WRITTEN RELATIVE 3 "a" ""'
refuse observe "$work/mutation" > /dev/null
replace_row 4 'WRITTEN RELATIVE 3 "a" "b"'
observe "$work/mutation" > "$work/actual"
grep -Fxq 'RELATIVE "a" "b"' "$work/actual"
printf '%s\n' 'M5 capture ledger mutations refused'
