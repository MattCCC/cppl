#!/usr/bin/env bash
# Materialize a diagnostic index for the current replay only. Never transfer
# entries by name alone. An overlapping or missing shard aborts the merge.
set -euo pipefail
export LC_ALL=C
here=$(cd "$(dirname "$0")" && pwd)
prior=$(cd "${1:?replay directory}" && pwd)
shift
(( $# >= 1 )) || exit 2
run=$(mktemp -d "$prior/merge.XXXXXXXX")
for shard in "$@"; do
    bash "$here/native.sh" retry-report "$shard" "$prior" matching >> "$run/rows"
done
sort "$run/rows" > "$run/sorted"
sort -cu -t $'\t' -k1,2 "$run/sorted"
awk -F '\t' '$1=="kernel-rejection" {print $2 "\t" $3}' "$prior/rejected" | sort > "$run/keys"
cut -f1,2 "$run/sorted" | cmp - "$run/keys"
{
    gzip -dc "$1" | sed -n '1p'
    cat "$run/sorted"
} | gzip -n -6 > "$run/history.tsv.gz"
bash "$here/native.sh" retry-report "$run/history.tsv.gz" "$prior" >&2
echo "$run/history.tsv.gz"
