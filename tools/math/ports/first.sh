#!/usr/bin/env bash
# Copy only original D1 statements. No specialized or rewritten applications.
set -euo pipefail
export LC_ALL=C
here=$(cd "$(dirname "$0")/.." && pwd)
source_dir=$(realpath -e "${1:?discovery directory}")
out=${2:?fresh output directory}
mkdir "$out"
cd "$out"
for name in stdlib mathcomp lean finset bitvec list fin set binary interval boolean lattice maps dictionary multiset vector; do
    awk -F '\t' '
        NF!=7 || $1!="D1" {exit 2}
        $2=="lean" && $3~/^((Exposed|Rewritten)(Int|Nat|Bool)|LogicBool|Nested(Int|Nat|Bool|Set)|Generic(Int|Nat|Bool|Set)|IntervalInt)\./ {next}
        {print}
    ' "$source_dir/$name.ir" > "$name.ir"
done
bash "$here/propose.sh" --draft
awk -v drafting=1 -f "$here/direct.awk" -f "$here/backlog/index.awk" *.ir *.unsupported *.refused drafts |
    sort > outcomes
awk -F '\t' '{n[$1]++} END{for(k in n)print k,n[k]}' outcomes | sort >&2
