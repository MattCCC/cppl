#!/usr/bin/env bash
# Stage exact source rows and regenerate both public views. This command
# never edits the library and never marks a proposal as proven.
set -euo pipefail
export LC_ALL=C
[[ $# == 4 ]] || { echo 'stage.sh PLAN PACKET INPUT OUT' >&2; exit 2; }
here=$(cd "$(dirname "$0")" && pwd)
math=$(dirname "$here")
plan=$(realpath -e "$1")
packet=$(realpath -e "$2")
input=$(realpath -e "$3")
src=$(realpath -e "$(head -1 "$plan/path")")
(cd "$plan" && sha256sum --quiet -c schedule.sha256)
(cd "$src" && sha256sum --quiet -c "$plan/discovery.sha256")
(cd "$input" && sha256sum --quiet -c "$math/environments.sha256")
(cd "$packet/archive" && sha256sum --quiet -c manifest)
cmp "$packet/archive/schedule.sha256" "$plan/schedule.sha256"
sha256sum < "$math/library.ir" | cmp - "$plan/library.sha256"
[[ -s $packet/selected ]] || { echo 'Empty selection' >&2; exit 2; }
mkdir "$4"
cd "$4"
gzip -dc "$packet/archive/journal.tsv.gz" | cut -f1-8 | cmp - "$plan/plan.tsv"
gzip -dc "$packet/archive/journal.tsv.gz" | awk -F '\t' 'BEGIN{OFS=FS}
    FILENAME==ARGV[1]{hash[$1,$2]=$4;next}
    $9=="selected" {print $3,$2,$1,hash[$1,$2]}
' "$plan/keys" - | sort > accepted.tsv
cmp accepted.tsv "$packet/accepted.tsv"
awk -F '\t' 'FILENAME==ARGV[1]{
        if(NF!=4 || $1 in want || used[$2]++)exit 2
        want[$1]=$3=="lean"?"lean":"rocq";next
    }
    $3 in want{if($2!=want[$3])exit 2;print;delete want[$3]}
    END{if(length(want))exit 2}' accepted.tsv "$src"/*.ir | sort > additions
awk -F '\t' 'BEGIN{OFS=FS}{print $3,$2,$1,"-","-"}' accepted.tsv > origins
bash "$math/native.sh" batch-keys origins "$packet/selected" additions | sort > actual
awk -F '\t' 'FILENAME==ARGV[1]{want[$1,$2];next}
    ($1,$2) in want{print;delete want[$1,$2]}
    END{if(length(want))exit 2}' origins "$plan/keys" | sort | cmp - actual
sort additions "$math/library.ir" > library.ir
sort -cu library.ir
mkdir render
bash "$math/render.sh" library.ir render
cut -f2- "$packet/selected" | sort > expected
for view in original translated; do
    sort "render/$view" > "$view.sorted"
    comm -23 expected "$view.sorted" | cmp - /dev/null
    bash "$math/native.sh" shortlist "render/$view" /dev/null "$math/local.txt" --audit \
        > /dev/null 2> "$view.audit"
    if grep -q '^same-form' "$view.audit"; then echo "Duplicate in $view" >&2; exit 1; fi
    # Historical hints are tracked separately. Require manual review if
    # either member of a newly flagged pair belongs to this selection.
    awk -F '\t' 'FILENAME==ARGV[1]{
            split($2,name,"(");sub(/^law math_/,"",name[1]);added[name[1]];next
        }
        $1=="possible-duplicate" && ($2 in added || $3 in added){print > "/dev/stderr";exit 2}
    ' expected "$view.audit"
done
bash "$math/families/pin.sh" library.ir "$input" > pins
cat additions accepted.tsv | sha256sum > accepted.sha256
sha256sum < expected > accepted-text.sha256
awk -F '\t' '$2=="lean"{print $3 FS $4}' additions | sort > sources.tsv
cut -f1 sources.tsv > laws.tsv
sha256sum sources.tsv laws.tsv > snapshot.sha256
wc -l additions library.ir render/laws
