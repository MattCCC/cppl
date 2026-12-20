#!/usr/bin/env bash
# Import diagnostics from a list expansion. Never run code from the packet.
set -euo pipefail
export LC_ALL=C
here=$(cd "$(dirname "$0")" && pwd)
db=$here/backlog/experiments/list-v2
case $1 in
    coverage)
        gzip -dc "$db/queue.tsv.gz" | awk -F '\t' '
            NR==FNR {if(NF!=6 || current[$3,$4]++)exit 2;dest[$3,$4]=$1;next}
            NF!=6 || seen[$3,$4]++ || !(($3,$4) in dest) {exit 2}
            {count[$1 "\t" dest[$3,$4]]++}
            END{for(k in count) print k "\t" count[k]}
        ' <(gzip -dc "$here/backlog/records.tsv.gz" "$here/backlog/deferred.tsv.gz") - | sort
        ;;
    check)
        stage=$(mktemp -d "$2/handoff.XXXXXXXX")
        # A matching name alone cannot establish that the source still
        # has the same type, premises and proof dependencies.
        gzip -dc "$db/queue.tsv.gz" > "$stage/history"
        awk -F '\t' '
            NR==FNR {if (wanted[$3,$4]++) exit 2;next}
            NF!=7 || $1!="D1" {exit 2}
            {
                src=$2=="lean"?"lean":($3~/^mathcomp\./?"mathcomp":"stdlib")
                if ((src,$3) in wanted) {print;delete wanted[src,$3]}
            }
            END{if(length(wanted))exit 2}
        ' "$stage/history" "$2"/../*.ir | sort | sha256sum | cut -d' ' -f1 | cmp - "$db/source.sha256"
        bash "$here/render.sh" "$here/library.ir" "$stage"
        bash "$here/native.sh" handoff "$1" "$db" "$2" "$stage/translated"
        ;;
    extract)
        bash "$here/native.sh" handoff "$1" "$db" "$2"
        ;;
    capture)
        # Root of v2, discovery, prior 677, fresh 677, slow retry,
        # original 132, retranslated 132, review decisions, new directory.
        [[ $# == 10 ]]
        packet=$2/handoff
        old=$2/final
        out=${10}
        mkdir "$out"
        for file in "$old"/*.ir; do cmp "$file" "$packet/$(basename "$file")"; done
        sort "$old"/*.ir > "$out/source"
        sort -cu "$out/source"
        sort "$3"/*.ir > "$out/current"
        comm -23 "$out/source" "$out/current" > "$out/missing"
        [[ ! -s $out/missing ]]
        sha256sum < "$out/source" | cut -d' ' -f1 > "$out/source.sha256"
        awk -f "$here/direct.awk" -f "$here/backlog/index.awk" "$old"/*.ir \
            "$old"/*.unsupported "$old"/*.refused "$old/aliases" "$old/candidates" |
            sort | gzip -n -9 > "$out/queue.tsv.gz"
        cmp "$packet/candidates" "$packet/selected"
        # Accept only local replay and selection directory names.
        replay=$(basename "$(cat "$packet/replay-path")")
        selection=$(basename "$(dirname "$(cat "$packet/selection-path")")")
        [[ $replay =~ ^replay\.[[:alnum:]]+$ && $selection =~ ^selection\.[[:alnum:]]+$ ]]
        sort "$packet/$replay/$selection/additions" > "$out/additions"
        comm -23 "$out/additions" "$out/source" > "$out/unknown"
        [[ ! -s $out/unknown ]]
        bash "$here/native.sh" handoff capture "$out" "$2" "$3" "$4" "$5" "$6" "$7" "$8" "$9" "$packet/$replay"
        gzip -n -9 < "$out/attempts.tsv" > "$out/attempts.tsv.gz"
        ;;
    *) echo "expected capture, coverage, check or extract" >&2; exit 2 ;;
esac
