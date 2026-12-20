#!/usr/bin/env bash
# Unverified declaration staging. Output is never a proof or a release input.
set -euo pipefail
export LC_ALL=C
here=$(cd "$(dirname "$0")" && pwd)
math=$(dirname "$here")
case ${1:-} in
    extract)
        [[ $# == 3 ]]
        mkdir "$3"
        out=$(realpath -e "$3")
        cd "$2"
        bash "$here/roles.sh" "$out" --signatures > "$out/signatures.tsv"
        bash "$here/roles.sh" "$out" --products > "$out/products.tsv"
        (cd "$out" && sha256sum -c "$here/signatures.sha256")
        ;;
    scan)
        [[ $# == 5 || $# == 6 ]]
        awk '$2=="math-public.ir"' "$math/environments.sha256" | (cd "$2" && sha256sum -c -)
        awk '$2=="lean.roles"' "$here/roles.sha256" | (cd "$3/roles" && sha256sum -c -)
        (cd "$4" && sha256sum -c "$here/signatures.sha256")
        bash "$math/native.sh" general "$2/math-public.ir" "$3/roles/lean.roles" \
            "$4/signatures.tsv" "$4/products.tsv" "$5" "${@:6}"
        if [[ $# == 5 ]]; then
            cut -f1 "$5/index.tsv" | cmp - <(cut -f1 "$3/roles/lean.roles")
        fi
        bash "$here/general.sh" audit "$5"
        ;;
    audit)
        [[ $# == 2 ]]
        cd "$2"
        tab=$'\t'
        cut -f1 sources.tsv | cmp - <(cut -f1 index.tsv)
        awk -F '\t' '
            NF!=7 || seen[$1]++ || $5!=offset {exit 2}
            $2=="native-syntax" || $2=="requires-model" {
                if ($6<1 || ($2=="native-syntax")!=($3==0))exit 2
                if ((getline line < "laws.tsv")!=1 || length(line)+1!=$6 ||
                    split(line,a,"\t")!=2 || a[1]!=$1 || a[2]!~/^law math_Lean(Esc)?_[[:alnum:]_]+\(/ ||
                    a[2]!~/\);$/ || a[2]~/;.|[[:cntrl:]#]/)exit 2
                print $1
                offset+=$6
                next
            }
            $6!=0 {exit 2}
            $2!~/^(unsupported|alias|grammar|published-source|excluded)$/ {exit 2}
            END {if((getline line < "laws.tsv")!=0)exit 2}
        ' index.tsv | cmp - <(cut -f1 binders.tsv)
        awk -F '\t' 'FNR==NR {
            if ($2=="native-syntax" || $2=="requires-model") keys[$1]=1
            if ($2=="alias" && !($3 in keys)) exit 2
            next
        }
        NF!=4 || !($1 in keys) || $3!~/^c:/ {exit 2}
        {key=substr($3,3);sub(/@\[.*$/,"",key);print $1 "\t" key}
        ' index.tsv references.tsv | sort -u > edges.tsv
        awk -F '\t' 'FILENAME==ARGV[1] {n[$1]++;next}
            ($2=="native-syntax" || $2=="requires-model") && n[$1]+0!=$3 {exit 2}
        ' edges.tsv index.tsv
        cut -f2 index.tsv | sort | uniq -c | awk '{print $2 "\t" $1}' | cmp - counts.tsv
        sort -t "$tab" -k3,3nr -k2,2nr -k1,1 dependencies.tsv > priority.tsv
        sort -t "$tab" -k4,4nr -k1,1 dependencies.tsv > type-priority.tsv
        (sha256sum index.tsv sources.tsv laws.tsv binders.tsv references.tsv edges.tsv blocked.tsv \
            dependencies.tsv priority.tsv type-priority.tsv gaps.tsv counts.tsv) > snapshot.sha256
        ;;
    take)
        [[ $# == 7 ]]
        run=$(realpath -e "$2")
        mode=$3
        key=$4
        limit=$5
        offset=$6
        [[ $limit =~ ^[1-9][0-9]{0,5}$ && $offset =~ ^(0|[1-9][0-9]{0,6})$ ]]
        mkdir "$7"
        out=$(realpath -e "$7")
        cd "$run"
        sha256sum --quiet -c snapshot.sha256
        case $mode in
            stage) file=index.tsv; column=2 ;;
            symbol) file=edges.tsv; column=2 ;;
            reason) file=blocked.tsv; column=2 ;;
            head) file=blocked.tsv; column=3 ;;
            id) file=index.tsv; column=1 ;;
            *) exit 2 ;;
        esac
        awk -F '\t' -v k="$key" -v col="$column" -v lo="$offset" -v n="$limit" \
            '$col==k && ++i>lo && i<=lo+n {print $1}' "$file" > "$out/ids"
        test -s "$out/ids"
        for part in index sources laws binders references blocked; do
            awk -F '\t' 'NR==FNR{take[$1];next} $1 in take' "$out/ids" "$part.tsv" > "$out/$part.tsv"
        done
        cut -f1 "$out/index.tsv" | sort | cmp - <(sort "$out/ids")
        wc -l "$out/ids" "$out/laws.tsv" "$out/blocked.tsv"
        ;;
    *)
        echo 'general.sh extract MATHLIB OUT | scan INPUT PORT_RUN METADATA OUT [IDS] | audit RUN' >&2
        echo 'general.sh take RUN stage|symbol|reason|head|id KEY LIMIT OFFSET OUT' >&2
        exit 2
        ;;
esac
