#!/usr/bin/env bash
# Exercise the real Markdown templates in isolation. Synthetic counts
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
        echo "accepted invalid reports or templates ($1)" >&2
        exit 1
    fi
    grep -Fq -- "$1" diagnostics || { cat diagnostics >&2; exit 1; }
    cmp readme.before README.md
    cmp status.before docs/STATUS.md
}

report 1 1234
refuse 'unresolved obligations' --update
report 0 1233
refuse 'manifest counts differ' --update
report 0 1234
printf '%064d\n' 43 > inputs
refuse 'missing or stale' --update
cp semantics/host-tree inputs
refuse 'run with --update'
grep -F 'The full native audit on ' docs/STATUS.md > history
bash scripts/m7-readme-stats.sh --update
grep -Fxq -- '- _1,234 theorems_ in the last [full Rocq audit](docs/evidence/1.2.0.md#native-kernel-checks).' README.md
grep -Fxq -- '- _2,345,678 native execution comparison states._' README.md
grep -Fxq -- '- _2/2 registered native verification obligations passed._' README.md
grep -Fxq 'The native audit covers 1,234 theorems, 2 of 2 registered obligations and 1 specification definitions.' docs/STATUS.md
grep -Fxq 'The host comparison covered 2,345,678 states. The Rocq comparison covered 34,567 states and 43 rule verdicts.' docs/STATUS.md
grep -F 'The full native audit on ' docs/STATUS.md | cmp - history
cp README.md readme.after
cp docs/STATUS.md status.after
bash scripts/m7-readme-stats.sh
bash scripts/m7-readme-stats.sh --update
cmp README.md readme.after
cmp docs/STATUS.md status.after

printf '1235\n' >> proofs/audited
report 0 1235
bash scripts/m7-readme-stats.sh --update
grep -Fq -- '- _1,235 theorems_' README.md
grep -Fq 'The native audit covers 1,235 theorems' docs/STATUS.md
printf 'A new full audit is pending.\n' >> docs/STATUS.md
refuse 'expected a unique match in docs/STATUS.md' --update
grep -F 'theorems_ in the last' readme.after >> README.md
refuse 'expected a unique match in README.md' --update
