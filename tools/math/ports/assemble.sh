#!/usr/bin/env bash
# Original renderings are retained even when a direct translation supersedes
# an adapter or the normalized target duplicates another declaration.
set -euo pipefail
export LC_ALL=C
here=$(cd "$(dirname "$0")" && pwd)
cd "${1:?port directory}"
test -s dag/shards
[[ ! -e queue.tsv && ! -e targets.tsv && ! -e ready.tsv ]] || exit 2
awk -f "$here/merge.awk" first/outcomes first/drafts dag/*.direct | sort > targets.tsv
touch aliases.tsv
awk -v queue=aliases.tsv -f "$here/../header.awk" targets.tsv > ready.tsv
gzip -dc "$here/../backlog/records.tsv.gz" "$here/../backlog/deferred.tsv.gz" > history
awk -f "$here/queue.awk" history first/outcomes ready.tsv aliases.tsv dag/*.tsv | sort > counts.tsv
awk -F '\t' '$4=="blocked" {print}' queue.tsv | gzip -n -6 > blocked.tsv.gz
awk -F '\t' '$6~/^proof\// {print}' queue.tsv | gzip -n -6 > historical-failures.tsv.gz
awk -F '\t' '$4=="blocked" {
    sub(/@\[.*/,"",$9)
    print $3 "\t" $8 "\t" $9
}' queue.tsv | sort | uniq -c | sort -rn > families
sort -k1,1nr -k2,2 gaps.tsv > symbols.tsv
awk -F '\t' '$3!="definition" {print $1 "\t" $2}' queue.tsv > statements
test "$(wc -l < statements)" = 290827
for view in templates law.in; do
    gzip -dc dag/*."$view".gz | awk -F '\t' '
        NF!=3 || $3!~/^law math_port_/ || $3!~/;$/ {exit 2}
        {print $1 "\t" $2}' | cmp - statements
done
gzip -n -6 < queue.tsv > queue.tsv.gz
sha256sum queue.tsv symbols.tsv families targets.tsv aliases.tsv ready.tsv counts.tsv first/drafts first/outcomes > content.sha256
sha256sum dag/* > shards.sha256
cat counts.tsv
