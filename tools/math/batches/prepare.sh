#!/usr/bin/env bash
# Resolve a complete discovery before scheduling any proof job.
set -euo pipefail
export LC_ALL=C
[[ $# == 2 || $# == 3 ]] || { echo 'prepare.sh DISCOVERY OUT [PREVIOUS_KEYS.gz]' >&2; exit 2; }
here=$(cd "$(dirname "$0")" && pwd)
math=$(dirname "$here")
src=$(realpath -e "$1")
mkdir "$2"
out=$(realpath -e "$2")
if [[ $# == 3 ]]; then gzip -dc "$3" > "$out/previous"; else touch "$out/previous"; fi
cd "$src"
sort matched | cmp - "$math/library.ir"
sha256sum candidates *.ir *.unsupported *.refused aliases > "$out/discovery.sha256"
awk -f "$math/direct.awk" -f "$math/backlog/index.awk" *.ir *.unsupported *.refused aliases candidates > "$out/status"
cd "$out"
printf '%s\n' "$src" > path
sha256sum < "$math/library.ir" > library.sha256
awk -F '\t' 'BEGIN{OFS=FS}
    FILENAME==ARGV[1]{pub[$2,$3];next}
    FILENAME==ARGV[2]{old[$3,$4]=$1;next}
    FILENAME==ARGV[3]{attempt[$1,$3]=$7;next}
    FILENAME==ARGV[4] && $1=="candidate"{k=$3 SUBSEP $6;name[k]=$4;part[k]=$5;next}
    FILENAME==ARGV[4]{next}
    {
        k=$1 SUBSEP $2
        if(!(k in name))exit 2
        id=name[k]
        env=$1=="lean"?"lean":"rocq"
        reason=(($1,id) in attempt?attempt[$1,id]:old[$1,id])
        if(!reason)reason="new"
        if((env,id) in pub)reason="published"
        print $1,$2,id,part[k],reason
        delete name[k]
    }
    END{if(length(name))exit 2}
' "$math/library.ir" <(gzip -dc "$math/backlog/records.tsv.gz") \
    <(gzip -dc "$math/backlog/recovery/outcomes.tsv.gz") status "$src/candidates" > origins
bash "$math/native.sh" batch-keys origins "$src/candidates" "$src"/*.ir > keys
gzip -n -9 -c keys > keys.gz
touch unscreened
awk -F '\t' 'BEGIN{OFS=FS}
    FILENAME==ARGV[1] {
        if(NF!=4 || length($3)!=64 || length($4)!=64 || previous[$1,$2]++)exit 2
        prior[$1,$2]=$3 FS $4;next
    }
    FILENAME==ARGV[2]{current[$1,$2]=$3 FS $4;next}
    FILENAME==ARGV[3]{
        if($5!="published" && ($1,$2) in prior)
            $5=prior[$1,$2]==current[$1,$2]?"unchanged":"new"
        if($5!="published" && $5!="unchanged")schedule[$1,$2]
        print > "pool.tsv";next
    }
    ($1,$2) in schedule {print;delete schedule[$1,$2]}
    END{if(length(schedule))exit 2}
' previous keys origins "$src/candidates" > unscreened
mkdir base
bash "$math/render.sh" "$math/library.ir" base
for view in original translated; do
    bash "$math/native.sh" shortlist "base/$view" unscreened "$math/local.txt" --recover > "$view.decisions"
    cut -f1,2 "$view.decisions" | cmp - <(cut -f1,2 unscreened)
done
touch references.tsv
awk -f "$here/plan.awk" "$math/library.ir" pool.tsv original.decisions translated.decisions \
    "$src"/*.ir "$src/candidates" | sort -t $'\t' -k1,1n -k2,2n -k3,3n -k4,4 -k5,5 > ranked
mkdir fresh-run witness-run
awk -F '\t' '$1<2' ranked | cut -f4- > fresh-run/candidates
awk -F '\t' '$1==2' ranked | cut -f4- > witness-run/candidates
(cd "$src" && sha256sum --quiet -c "$out/discovery.sha256")
sha256sum < "$math/library.ir" | cmp - library.sha256
sha256sum discovery.sha256 library.sha256 keys plan.tsv references.tsv fresh-run/candidates witness-run/candidates > schedule.sha256
wc -l plan.tsv unscreened fresh-run/candidates witness-run/candidates
