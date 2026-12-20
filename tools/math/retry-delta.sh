#!/usr/bin/env bash
# Diagnostic only. Retry new or changed kernel failures against an older
# experiment. No historical proof outcome can enter the selected library.
set -euo pipefail
export LC_ALL=C
here=$(cd "$(dirname "$0")" && pwd)
prior=$(cd "${1:?replay directory}" && pwd)
history=$(realpath -e "${2:?reference outcomes.tsv.gz}")
run=$(mktemp -d "$prior/delta.XXXXXXXX")
echo "$run"
cd "$run"
mkdir subset
sort "$prior/../candidates" | cmp - "$prior/accounted"
{ cat "$prior/review"; cut -f2- "$prior/rejected"; } | sort | cmp - "$prior/accounted"
sort -cu "$prior/accounted"
bash "$here/native.sh" retry-report "$history" "$prior" delta > selected
awk -F '\t' '
    FILENAME==ARGV[1] {want[$1,$2]=1;next}
    NF!=4 {exit 2}
    $1=="kernel-rejection" && ($2,$3) in want {
        print;delete want[$2,$3]
    }
    END {for(k in want)exit 2}
' selected "$prior/rejected" > subset/rejected
touch subset/review
cut -f2- subset/rejected | sort > candidates
cp candidates subset/accounted
if [[ ! -s candidates ]]; then
    echo "No new or changed kernel rejections" >&2
    exit 0
fi
bash "$here/retry-all.sh" "$run/subset" > sweep
sweep=$(head -1 sweep)
cp "$sweep/outcomes.tsv.gz" "$sweep/counts.tsv" .
bash "$here/native.sh" retry-report "$run/outcomes.tsv.gz" "$run/subset" >&2
