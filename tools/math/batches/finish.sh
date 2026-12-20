#!/usr/bin/env bash
# Produce a proposal and a compact record of every decision. Only the
# full library validation can promote proposed rows into a release.
set -euo pipefail
export LC_ALL=C
[[ $# == 4 ]] || { echo 'finish.sh PLAN SCREEN PREMISES OUT' >&2; exit 2; }
here=$(cd "$(dirname "$0")" && pwd)
math=$(dirname "$here")
plan=$(realpath -e "$1")
screen=$(realpath -e "$2")
probe=$(realpath -e "$3")
mkdir "$4"
out=$(realpath -e "$4")
(cd "$plan" && sha256sum --quiet -c schedule.sha256)
(cd "$screen" && sha256sum --quiet -c screen.sha256)
cmp "$plan/checked-bin.sha256" "$screen/checked-bin.sha256"
gzip -dc "$screen/keys.gz" | cmp - "$plan/keys"
sha256sum < "$math/library.ir" | cmp - "$plan/library.sha256"
cd "$out"
# An earlier, broader probe run is usable only if the entire proposal
# was included byte for byte. Check every group, also those held back.
sort "$probe/source" > source
comm -23 "$screen/proposed" source > missing
[[ ! -s missing ]] || { echo 'Missing premise probes' >&2; exit 1; }
awk -F '\t' 'BEGIN{OFS=FS}
    NF!=3 || seen[$1,$2]++ {exit 2}
    $3~/ expects / {
        sub(/^law math_/,"law math_premise_probe_",$3)
        sub(/ proves .*/," proves (false);",$3)
        print
    }' "$probe/source" | cmp - "$probe/probes"
touch aliases blocked review rejected
awk -v queue=aliases -f "$math/header.awk" "$probe/probes" > candidates
cmp candidates "$probe/candidates"
cmp aliases "$probe/aliases"
if [[ -s candidates ]]; then
    groups=("$probe"/replay.*)
    [[ ${#groups[@]} == 1 ]]
    cp "${groups[0]}"/{review,rejected} .
    sort candidates | cmp - "${groups[0]}/accounted"
    { cat review; cut -f2- rejected; } | sort | cmp - "${groups[0]}/accounted"
fi
awk -F '\t' 'BEGIN{OFS=FS}
    FILENAME==ARGV[1]{state[$1,$2]="contradictory";next}
    FILENAME==ARGV[2]{
        if($1!="resource-limit" && $1!="kernel-rejection")exit 2
        state[$2,$3]=$1=="resource-limit"?"probe-limit":"unknown";next
    }
    FILENAME==ARGV[3]{
        if(NF!=5 || $3!="duplicate" || !(($4,$5) in state))exit 2
        state[$1,$2]=state[$4,$5];next
    }
    !(($1,$2) in state){exit 2}
    {print $1,$2,state[$1,$2];delete state[$1,$2]}
    END{if(length(state))exit 2}' review rejected aliases "$probe/probes" | sort > probes.tsv
awk -F '\t' '$3=="contradictory"{print $1 FS $2}' probes.tsv | cmp - "$probe/contradicted"
awk -F '\t' '$3!="contradictory"{print $1 FS $2}' probes.tsv | cmp - "$probe/unknown"
awk -F '\t' 'FILENAME==ARGV[1]{if($3!="unknown")bad[$1,$2]=$3;next}
    ($1,$2) in bad{print $1 FS $2 FS bad[$1,$2] > "blocked";next}
    {print}' probes.tsv "$screen/proposed" > selected
mkdir archive
awk -f "$here/journal.awk" "$screen/attempts.tsv" "$screen/deferred" "$screen/assessment" \
    blocked "$plan/keys" "$plan/plan.tsv" > journal.tsv
sort -o accepted.tsv accepted.tsv
cut -f2,3 accepted.tsv | awk -F '\t' '{print $2 FS $1}' | sort | cmp - <(cut -f1,2 selected)
for name in probes journal; do gzip -n -9 -c "$name.tsv" > "archive/$name.tsv.gz"; done
for name in attempts.tsv assessment deferred; do gzip -n -9 -c "$screen/$name" > "archive/$name.gz"; done
cp "$screen"/{checked-bin.sha256,keys.gz,screen.sha256} archive/
cp "$plan"/{schedule.sha256,library.sha256,discovery.sha256} archive/
cut -f9 journal.tsv | sort | uniq -c | awk '{print $2 "\t" $1}' > archive/counts.tsv
(cd archive && sha256sum *.gz *.tsv *.sha256 > manifest)
wc -l journal.tsv selected
