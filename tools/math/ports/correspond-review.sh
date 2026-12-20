#!/usr/bin/env bash
# A conservative work queue, separate from type correspondence and proof replay.
set -euo pipefail
export LC_ALL=C
[[ $# == 3 ]] || { echo 'correspond-review.sh OPEN COMPARED OUT' >&2; exit 2; }
root=$(cd "$(dirname "$0")/../../.." && pwd)
math=$root/tools/math
src=$(realpath -e "$1")
comp=$(realpath -e "$2")
(cd "$comp" && sha256sum --quiet -c comparison.sha256)
(cd "$root" && sha256sum --quiet -c "$comp/inputs.sha256")
cmp "$math/backlog/general/checks/inputs.sha256" "$src/snapshot.sha256"
(cd "$src" && sha256sum --quiet -c snapshot.sha256)
mkdir "$3"
out=$(realpath -e "$3")
(
    cd "$root"
    sha256sum tools/math/{library.ir,local.txt,ports/correspond-review.sh,ports/typed-release.tsv,ports/lower.cpp} \
        tools/math/ports/{release-view.awk,recovered.tsv,accepted.tsv} \
        tools/math/native/{shortlist,parse,signature,collection}.cpp
) > "$out/review-inputs.sha256"
gzip -dc "$comp/outcomes.tsv.gz" > "$out/outcomes"
awk -F '\t' '
    NR==FNR {
        if(NF!=7 || seen[$1]++)exit 2
        if($6=="defeq" || $6=="transport")keep[$1]=1
        next
    }
    $1 in keep {print "lean\t" $0; delete keep[$1]}
    END {if(length(keep))exit 2}
' "$out/outcomes" "$src/laws.tsv" > "$out/confirmed"
bash "$math/native.sh" lower "$out/unsupported" general < "$out/confirmed" > "$out/projected"
{ cut -f2 "$out/projected"; cut -f2 "$out/unsupported"; } | sort | cmp - <(cut -f2 "$out/confirmed" | sort)
mkdir "$out/base"
bash "$math/render.sh" "$math/library.ir" "$out/base"
diff -qr --exclude='*.md' --exclude=third_party "$out/base/math" "$root/stdlib/include/cppl/math"
for view in original translated; do
    # Reconstruct the pre-selection comparison. The typed release is the
    # output of this screen and must not disqualify itself on regeneration.
    awk -f "$math/ports/release-view.awk" "$math/ports"/{recovered,accepted}.tsv "$out/base/$view" > "$out/$view.base"
    bash "$math/native.sh" shortlist "$out/$view.base" "$out/projected" "$math/local.txt" --decisions \
        > "$out/$view.tsv" 2> "$out/$view.log"
    cut -f1,2 "$out/$view.tsv" | cmp - <(cut -f1,2 "$out/projected")
done
cd "$out"
awk -F '\t' '
    BEGIN{OFS=FS}
    FILENAME==ARGV[1] {excluded[$2]=$3;next}
    FILENAME==ARGV[2] {if(NF!=4)exit 2; first[$2]=$3; a[$2]=$4; next}
    FILENAME==ARGV[3] {if(NF!=4)exit 2; last[$2]=$3; b[$2]=$4; next}
    {
        id=$1
        if($6!="defeq" && $6!="transport")reason="unconfirmed"
        else if(id in excluded)reason="no-projection"
        else if(!(id in first) || !(id in last))exit 2
        else if(first[id]!="review")reason=first[id]
        else if(last[id]!="review")reason=last[id]
        else if($3!="no-shape-match")reason=$3
        else reason="review"
        print id,$6,reason,first[id]?first[id]:"-",a[id]?a[id]:"-",last[id]?last[id]:"-",b[id]?b[id]:"-"
    }
' unsupported original.tsv translated.tsv outcomes > review.tsv
cut -f1,2 review.tsv | cmp - <(cut -f1,6 outcomes)
awk -F '\t' '{c[$3]++} END{for(i in c) print i "\t" c[i]}' review.tsv | sort > review-totals.tsv
gzip -n -9 -c review.tsv > review.tsv.gz
(cd "$root" && sha256sum --quiet -c "$out/review-inputs.sha256")
cp "$comp/comparison.sha256" .
sha256sum comparison.sha256 review-inputs.sha256 review.tsv.gz review-totals.tsv > review.sha256
cat review-totals.tsv
