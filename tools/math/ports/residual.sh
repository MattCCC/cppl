#!/usr/bin/env bash
# Preserve the complete P5 routing and exact inputs of unsuccessful attempts.
# Discovery only. A matching key or checksum never supplies proof evidence.
set -euo pipefail
export LC_ALL=C
here=$(cd "$(dirname "$0")" && pwd)
queue=$here/../backlog/ports/queue.tsv.gz
tab=$'\t'
keys() { cut -f1,2 | sort; }
if [[ ${1:-} == list ]]; then
    root=$here/../backlog/schemas
    (cd "$root" && sha256sum --quiet -c snapshot.sha256)
    gzip -dc "$queue" | keys | sha256sum | cmp - "$root/keys.sha256"
    paste <(gzip -dc "$queue" | keys) <(gzip -dc "$root/routes.tsv.gz") |
        awk -F '\t' -v stage="${2:?stage}" -v reason="${3:--}" '
            NF!=7 {exit 2}
            $3==stage && (reason=="-" || reason==$4) {print}
            END{if(NR!=296619)exit 2}'
    exit
fi
if (( $# != 5 )); then
    echo "usage: residual.sh P5 REPLAY PRIOR_REPLAY ASCII_REPLAY OUTPUT" >&2
    exit 2
fi
scan=$1
out=$5
mkdir "$out"
work=$(mktemp -d "$scan/residual.XXXXXXXX")
gzip -dc "$queue" | keys > "$work/keys"
sort -cu "$work/keys"
test "$(wc -l < "$work/keys")" -eq 296619
sha256sum < "$work/keys" > "$out/keys.sha256"
sort -t "$tab" -k1,1 -k2,2 "$scan/diagnostics.tsv" > "$work/ordered"
awk -F '\t' 'NF!=11{exit 2} {print $1 "\t" $2}' "$work/ordered" | cmp - "$work/keys"
cut -f7-11 "$work/ordered" | gzip -n -9 > "$out/routes.tsv.gz"
cut -f7 "$work/ordered" | sort | uniq -c | awk '{print $2 "\t" $1}' | cmp - "$scan/counts.tsv"
cp "$scan/counts.tsv" "$out/counts.tsv"
verify() {
    { cat "$1/review"; cut -f2- "$1/rejected"; } | sort | cmp - <(sort "$2")
}
verify "$2" "$scan/candidates"
# The historical retry contains only the previously rejected subset.
{ cat "$3/review"; cut -f2- "$3/rejected"; } | sort > "$work/prior"
comm -23 "$work/prior" <(sort "$scan/previous.tsv") > "$work/unknown"
test ! -s "$work/unknown"
awk -F '\t' 'NR==FNR {if ($1=="cpp-semantic") retry[$2,$3];next}
    ($1,$2) in retry {print; delete retry[$1,$2]}
    END {if(length(retry))exit 2}' "$3/rejected" "$scan/lowered.tsv" > "$work/current"
verify "$4" "$work/current"
# Store exact units before elaboration and exact statement bytes after it.
awk -F '\t' 'BEGIN{OFS=FS}
    NR==FNR {if(NF!=4)exit 2; err[$1,$2]=$3 "/" $4; next}
    ($1,$2) in err {print "elaboration",err[$1,$2],$0; delete err[$1,$2]}
    END {if(length(err))exit 2}' "$scan/elaboration.tsv" "$scan/units.tsv" > "$work/attempts"
for pair in "delta:$2" "prior:$3" "ascii:$4"; do
    awk -F '\t' -v tag="${pair%%:*}" 'NF!=4{exit 2} {print tag "\t" $0}' \
        "${pair#*:}/rejected" >> "$work/attempts"
done
sort "$work/attempts" | gzip -n -9 > "$out/attempts.tsv.gz"
sort "$4/review" | gzip -n -9 > "$out/ascii-review.tsv.gz"
(cd "$out" && sha256sum keys.sha256 counts.tsv *.tsv.gz > snapshot.sha256)
