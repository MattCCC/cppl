#!/usr/bin/env bash
# Audit the selected typed Lean statements without accepting any proof.
# The publication check (tools/math/check.sh) always replays the headers.
set -euo pipefail
export LC_ALL=C
[[ $# == 3 ]] || { echo 'check-typed-release.sh OPEN INPUT_DIR OUT' >&2; exit 2; }
here=$(cd "$(dirname "$0")" && pwd)
math=$(dirname "$here")
general=$math/backlog/general
src=$(realpath -e "$1")
input=$(realpath -e "$2")
mkdir "$3"
out=$(realpath -e "$3")
bash "$here/check-correspond.sh"
cmp "$general/snapshot.sha256" "$src/snapshot.sha256"
(cd "$src" && sha256sum --quiet -c snapshot.sha256)
awk '$2=="math-public.ir"' "$math/environments.sha256" | (cd "$input" && sha256sum --quiet -c -)
bash "$math/native.sh" correspond "$src" "$input/math-public.ir" "$general/checks" "$out"
gzip -dc "$general/correspondence/outcomes.tsv.gz" > "$out/outcomes"
cut -f1-5 "$out/pairs.tsv" | cmp - <(cut -f1-5 "$out/outcomes")
awk -F '\t' 'NR==FNR{if($6=="defeq" || $6=="transport")keep[$1]; next}
    $1 in keep {print "lean" FS $0;delete keep[$1]}
    END{if(length(keep))exit 2}' "$out/outcomes" "$src/laws.tsv" > "$out/confirmed"
bash "$math/native.sh" lower "$out/unsupported" general < "$out/confirmed" > "$out/projected"
{ cut -f2 "$out/projected"; cut -f2 "$out/unsupported"; } | sort | cmp - <(cut -f2 "$out/confirmed" | sort)
bash "$math/native.sh" typed-review "$general/correspondence" "$src/laws.tsv" "$out/projected" "$out"
cut -f1 "$here/typed-release.tsv" > "$out/ids"
sort -cu "$out/ids"
awk -F '\t' 'NR==FNR{want[$1];next} $1 in want {print $7}' \
    "$out/ids" "$out/pairs.tsv" | sort -u > "$out/modules"
gzip -dc "$general/module-notices.txt.gz" | awk '
    NR==FNR {want["[" $0 "]"];next}
    /^\[/ {copy_section=($0 in want);delete want[$0]}
    copy_section {print}
    END{if(length(want))exit 2}
' "$out/modules" - | cmp - "$math/../../stdlib/include/cppl/math/third_party/Lean-typed-notices.txt"
test -s "$out/ids"
awk -F '\t' 'NR==FNR{want[$1];next}
    $1 in want {print $1 FS $3 FS $4;delete want[$1]}
    END{if(length(want))exit 2}' "$out/ids" "$out/joined" | cmp - "$here/typed-release.tsv"
mkdir "$out/render"
bash "$math/render.sh" "$math/library.ir" "$out/render"
awk -F '\t' 'NR==FNR{want[$1];next}
    $1 in want {print "D1" FS "lean" FS $1 FS $7 FS $8 FS $9 FS $10;delete want[$1]}
    END{if(length(want))exit 2}' "$out/ids" "$out/pairs.tsv" | sort | cmp - "$out/render/typed.ir"
# The formal source, original C++L and comparison views must agree by ID.
# Include both accepted and withheld rows in the historical review order.
for view in original translated; do
    awk -f "$here/release-view.awk" "$here"/{recovered,accepted}.tsv "$out/render/$view" > "$out/$view.base"
    bash "$math/native.sh" shortlist "$out/$view.base" "$out/eligible" "$math/local.txt" --decisions \
        > "$out/$view.decisions" 2> "$out/$view.log"
    cut -f1,2 "$out/$view.decisions" | cmp - <(cut -f1,2 "$out/eligible")
    awk -F '\t' 'NR==FNR{want[$1];next}
        $2 in want {if($3!="review")exit 2;delete want[$2]}
        END{if(length(want))exit 2}' "$out/ids" "$out/$view.decisions"
done
awk -F '\t' 'NR==FNR{published[$1];next}
    FILENAME==ARGV[2]{reason[$1]=$2;next}
    FILENAME==ARGV[3]{first[$2]=$3;next}
    FILENAME==ARGV[4]{
        reason[$2]=($2 in published?"published":first[$2]!="review"?first[$2]:$3)
        next
    }
    {
        if(!($1 in reason))exit 2
        print $1 FS reason[$1] FS $2
        delete reason[$1]
    }
    END{if(length(reason))exit 2}
' "$out/ids" "$out/deferred" "$out/original.decisions" "$out/translated.decisions" "$out/outcomes" > "$out/status.tsv"
gzip -n -9 -c "$out/status.tsv" > "$out/status.tsv.gz"
cmp "$out/status.tsv.gz" "$general/admission/status.tsv.gz"
bash "$here/check-admission.sh"
cut -f2 "$out/status.tsv" | sort | uniq -c
