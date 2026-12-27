#!/usr/bin/env bash
# Validate reports in isolation and check that documentation stays unchanged. Synthetic counts
# here must never be treated as evidence or written into the checkout.
set -euo pipefail
root=$1
work=$(mktemp -d "$2/readme.XXXXXXXX")
cd "$work"
mkdir -p scripts docs tools/formal/audit proofs semantics
cp "$root/scripts/m7-readme-stats.sh" scripts/
cp "$root/README.md" .
cp "$root/docs/STATUS.md" docs/
export CPPL_NATIVE_OBLIGATIONS_DIR="$work/proofs"
export CPPL_NATIVE_SEMANTICS_DIR="$work/semantics"

printf '%s\n' 'cat inputs' > tools/formal/native_tree.sh
printf '%064d\n' 42 > inputs
cp inputs semantics/host-tree
printf 'one\ntwo\n' > tools/formal/audit/obligations.tsv
awk 'BEGIN { for (i = 1; i <= 1234; ++i) print i }' > proofs/audited
printf 'example\n' > proofs/specified
printf 'Native semantics: 2345678 states agree with the reference\n' > semantics/host-passed
printf 'Rocq semantics: 34567 states and 43 rule verdicts agree; 3 theorems closed\ntree\t%s\n' \
    "$(<inputs)" > semantics/semantics-passed
report() {
    printf 'Native obligations: 2 proven at their statements, %s unresolved; %s audited theorems, 1 definitions of the specification\ntree\t%s\n' \
        "$1" "$2" "$(<inputs)" > proofs/obligations-passed
}
refuse() {
    cp README.md readme.before
    cp docs/STATUS.md status.before
    if bash scripts/m7-readme-stats.sh "${@:2}" > diagnostics 2>&1; then
        echo "accepted invalid reports ($1)" >&2
        exit 1
    fi
    grep -Fq -- "$1" diagnostics || { cat diagnostics >&2; exit 1; }
    cmp readme.before README.md
    cmp status.before docs/STATUS.md
}

report 1 1234
refuse 'unresolved obligations'
report 0 1233
refuse 'manifest counts differ'
report 0 1234
printf '%064d\n' 43 > inputs
refuse 'missing or stale'
cp semantics/host-tree inputs
refuse 'usage:' --update
bash scripts/m7-readme-stats.sh > counts
grep -Fxq '1,234 theorems, 2 registered obligations, 1 specification definitions' counts
grep -Fxq '2,345,678 native states, 34,567 Rocq states, 43 rule verdicts' counts
printf '1235\n' >> proofs/audited
report 0 1235
bash scripts/m7-readme-stats.sh | grep -F '1,235 theorems'
cmp readme.before README.md
cmp status.before docs/STATUS.md
