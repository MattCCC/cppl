#!/usr/bin/env bash
# Index original Lean proof terms once, then seek to selected bodies.
# Neither masks nor root shapes confer any proof status.
set -euo pipefail
export LC_ALL=C
here=$(cd "$(dirname "$0")" && pwd)
native=$here/../native.sh
check_index() {
    (cd "$1" && sha256sum --quiet -c "$here/proof-pages.sha256")
}
case ${1:-} in
    index)
        [[ $# == 5 ]]
        mkdir "$5"
        dir=$(realpath -e "$5")
        cp "$4" "$dir/terms.tsv"
        (cd "$dir" && tail -1 "$here/terms.sha256" | sha256sum --quiet -c -)
        gzip -dc "$2" | tee "$dir/lean.t1" | sha256sum | sed 's/  -$/  lean.t1/' |
            cmp - <(head -1 "$here/terms.sha256")
        (cd "$3" && sha256sum --quiet -c snapshot.sha256)
        bash "$native" proof-pages index "$dir"
        check_index "$dir"
        bash "$here/general-proofs.sh" plan "$dir" "$3" "$dir/plan"
        ;;
    plan)
        [[ $# == 4 ]]
        check_index "$2"
        (cd "$3" && sha256sum --quiet -c snapshot.sha256)
        mkdir "$4"
        awk -F '\t' 'BEGIN{OFS=FS}
            FILENAME==ARGV[1] {
                if(NF!=8)exit 2
                if($8!="-"){mod[$1]=$2;head[$1]=$7;mask[$1]=$8}
                next
            }
            FILENAME==ARGV[2] {
                if(NF!=4 || !($1 in mod) || mod[$1]!=$2) exit 2
                delete mod[$1]
                next
            }
            {
                if(NF!=7 || !($1 in head)) exit 2
                if($2=="native-syntax" || $2=="requires-model")
                    print $1,$2,$3,head[$1],mask[$1]
                delete head[$1]
            }
            END{if(length(mod) || length(head))exit 2}
        ' "$2/pages.tsv" "$3/sources.tsv" "$3/index.tsv" > "$4/roots.tsv"
        awk -F '\t' 'BEGIN{OFS=FS}
            {all[$4]++;if($2=="native-syntax")direct[$4]++}
            END{for(h in all)print h,direct[h]+0,all[h]}
        ' "$4/roots.tsv" | sort -t $'\t' -k2,2nr -k3,3nr -k1,1 > "$4/priority.tsv"
        (cd "$4" && sha256sum roots.tsv priority.tsv > plan.sha256)
        ;;
    select)
        [[ $# == 7 ]]
        dir=$here/../backlog/general
        (cd "$dir" && sha256sum --quiet -c metadata.sha256)
        [[ $2 == native-syntax || $2 == requires-model || $2 == all ]]
        [[ $4 =~ ^[1-9][0-9]{0,5}$ && $5 =~ ^(0|[1-9][0-9]{0,6})$ ]]
        mkdir "$7"
        output=$(realpath -e "$7")
        (cd "$6" && sha256sum --quiet -c snapshot.sha256 && cmp "$dir/snapshot.sha256" snapshot.sha256)
        gzip -dc "$dir/roots.tsv.gz" | awk -F '\t' -v stage="$2" -v head="$3" -v n="$4" -v lo="$5" '
            NF!=5 {exit 2}
            (stage=="all" || $2==stage) && $4==head && ++i>lo && i<=lo+n {print}
        ' > "$output/roots.tsv"
        test -s "$output/roots.tsv"
        cut -f1 "$output/roots.tsv" > "$output/ids"
        for part in laws binders sources references; do
            awk -F '\t' 'NR==FNR{take[$1]; next} $1 in take' "$output/ids" "$6/$part.tsv" > "$output/$part.tsv"
        done
        cut -f1 "$output/laws.tsv" | cmp - "$output/ids"
        wc -l "$output/ids"
        ;;
    take)
        [[ $# == 4 ]]
        check_index "$2"
        bash "$native" proof-pages take "$2" "$3" "$4"
        ;;
    *)
        echo "general-proofs.sh index LEAN_T1_GZ GENERAL_RUN TERMS_TSV OUT" >&2
        echo "general-proofs.sh select STAGE HEAD LIMIT OFFSET GENERAL_RUN OUT" >&2
        echo "general-proofs.sh plan PAGES GENERAL_RUN OUT | take PAGES IDS OUT" >&2
        exit 2
        ;;
esac
