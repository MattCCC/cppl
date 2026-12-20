#!/usr/bin/env bash
# From the repository root: bash tests/support/bounded.sh bash tools/math/list-tests/check.sh
set -euo pipefail
export LC_ALL=C
here=$(cd "$(dirname "$0")" && pwd)
mkdir -p tmp/list-expansion
run=$(mktemp -d tmp/list-expansion/test.XXXXXXXX)
awk -v dir="$run" -f "$here/cases.awk" > "$run/input"
awk -v rejected="$run/rejected" -f "$here/../list.awk" "$run/input" > "$run/actual"
cmp "$run/expected" "$run/actual"
cmp "$run/refusals" "$run/rejected"

# A failed carrier or function check must stop before an invalid sequence
# handle reaches the comparison, also in GNU awk's POSIX mode.
POSIXLY_CORRECT=1 awk -v rejected="$run/posix-rejected" -f "$here/../list.awk" "$run/input" > "$run/posix"
cmp "$run/expected" "$run/posix"
cmp "$run/refusals" "$run/posix-rejected"

# No proper token prefix of an accepted type may become a declaration.
awk -F '\t' 'BEGIN {OFS=FS}
    NR==FNR {ok[$1]=1;next}
    $3 in ok {
        n=split($5,t," "); id=$3; $5=""
        for(i=1;i<=n;i++){
            $3=id "_cut_" i;print
            $5=$5 (i==1?"":" ") t[i]
        }
    }' "$run/expected" "$run/input" > "$run/prefixes"
awk -v rejected="$run/cuts" -f "$here/../list.awk" "$run/prefixes" > "$run/leaked"
[[ ! -s "$run/leaked" && -s "$run/cuts" ]]
cut -f3 "$run/prefixes" | cmp - <(cut -d' ' -f1 "$run/cuts")
wc -l "$run/actual" "$run/rejected" "$run/cuts"
