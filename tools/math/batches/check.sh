#!/usr/bin/env bash
# Verify the archived decision ledger without rerunning the prover.
# The publication check still replays the complete released library.
set -euo pipefail
export LC_ALL=C
[[ $# == 1 || $# == 2 ]] || { echo 'check.sh SCRATCH [ARCHIVE]' >&2; exit 2; }
here=$(cd "$(dirname "$0")" && pwd)
math=$(dirname "$here")
db=$(cd "${2:-$math/backlog/batches}" && pwd -P)
work=$(mktemp -d "$1/ledger.XXXXXXXX")
(cd "$db" && sha256sum --quiet -c manifest)
cd "$work"
for name in probes.tsv journal.tsv keys attempts.tsv deferred assessment; do
    gzip -dc "$db/$name.gz" > "$name"
done
cut -f1-8 journal.tsv > plan.tsv
sha256sum "$db/discovery.sha256" "$db/library.sha256" | sed 's@  .*/@  @' > inputs
sha256sum keys plan.tsv >> inputs
head -4 "$db/schedule.sha256" | cmp - inputs
sha256sum attempts.tsv assessment deferred > phases
head -3 "$db/screen.sha256" | cmp - phases
(cd "$db" && sha256sum checked-bin.sha256 keys.gz) | cmp - <(tail -2 "$db/screen.sha256")
awk -F '\t' '
    NF!=4 || seen[$1,$2]++ {exit 2}
    {for(i=3;i<=4;i++)if(length($i)!=64 || $i~/[^0-9a-f]/)exit 2}' keys
cut -f1,2 keys | cmp - <(cut -f1,2 plan.tsv)
# Every fresh timeout gets one individual retry, and only those rows.
awk -F '\t' '$3=="fresh-run" && $4=="resource-limit"{print $1 FS $2}' attempts.tsv | sort > retry
awk -F '\t' '$3=="slow"{print $1 FS $2}' attempts.tsv | sort | cmp - retry
awk -F '\t' 'FILENAME==ARGV[1] {
        if(NF!=3 || seen[$1,$2]++ || $3!~/^(contradictory|probe-limit|unknown)$/)exit 2
        if($3!="unknown")bad[$1,$2]=$3
        next
    }
    $3=="candidate" && ($1,$2) in bad {print $1 FS $2 FS bad[$1,$2]}' probes.tsv assessment > blocked
awk -f "$here/journal.awk" attempts.tsv deferred assessment blocked keys plan.tsv | cmp - journal.tsv
cut -f9 journal.tsv | sort | uniq -c | awk '{print $2 "\t" $1}' | cmp - "$db/counts.tsv"
sort accepted.tsv | cmp - "$math/ports/accepted.tsv"
bash "$here/keys.sh" "$db" | gzip -dc | sha256sum | cmp - "$db/update.sha256"
awk -F '\t' 'FILENAME==ARGV[1]{if(added[$1]++)exit 2;next}
    !($3 in added)' accepted.tsv "$math/library.ir" | sha256sum | cmp - "$db/library.sha256"
