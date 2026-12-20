#!/usr/bin/env bash
# The queue is a work list. It never grants evidence or adds declarations.
set -euo pipefail
export LC_ALL=C
here=$(cd "$(dirname "$0")" && pwd)
root=$(cd "$here/../.." && pwd)
db=$here/backlog
cache=$root/tmp/math-backlog
families=(stdlib mathcomp lean finset bitvec list fin set binary interval boolean lattice)
fail() { echo "$*" >&2; exit 2; }
snapshot() {
    local dir=$1
    (cd "$dir" && cat stdlib.ir mathcomp.ir lean.ir finset.ir bitvec.ir list.ir fin.ir set.ir binary.ir interval.ir boolean.ir lattice.ir)
}
install_snapshot() {
    local dir=$1 path=$2 staging
    mkdir -p "$cache"
    staging=$(mktemp "$cache/records.XXXXXXXX")
    snapshot "$dir" | gzip -n -6 > "$staging"
    [[ $(gzip -dc "$staging" | sha256sum | cut -d' ' -f1) == "$path" ]] || fail 'snapshot mismatch'
    mv "$staging" "$cache/$path.ir.gz"
}
verify() {
    (cd "$db" && sha256sum --quiet -c inputs.sha256)
}
load_snapshot() {
    hash=$(cat "$db/snapshot.sha256")
    [[ $hash =~ ^[0-9a-f]{64}$ ]] || exit 2
    if [[ ! -f $cache/$hash.ir.gz ]]; then
        dir=$(bash "$here/discover.sh" "${CPPL_MATH_INPUT:-$root/tmp/math-input}")
        install_snapshot "$dir" "$hash"
    fi
    [[ $(gzip -dc "$cache/$hash.ir.gz" | sha256sum | cut -d' ' -f1) == "$hash" ]] || fail 'corrupt snapshot'
}
single_gaps() {
    gzip -dc "$cache/$hash.ir.gz" |
        awk -v partition="$1" -v symbol="$2" -f "$db/gaps.awk" <(gzip -dc "$db/records.tsv.gz") -
}
case ${1:-summary} in
    verify)
        verify
        gzip -dc "$db/records.tsv.gz" "$db/deferred.tsv.gz" |
            awk -F '\t' 'NF!=6 || seen[$3,$4]++ {exit 2} {print $1 "\t" $2}' |
            sort | uniq -c | awk 'BEGIN{OFS="\t"} {print $2,$3,$1}' | cmp - "$db/counts.tsv"
        bash "$here/backlog.sh" plan 128 |
            awk -F '\t' '
                NR==FNR {
                    if ($1~/^(decode|translate|proof)$/) left[$1,$2,$5]++
                    next
                }
                {
                    k=$1 SUBSEP $2 SUBSEP $5
                    if (NF!=6 || $3!=128 || $4!=offset[k]+0 ||
                        $6<1 || $6!=(left[k]<128 ? left[k] : 128)) exit 2
                    left[k]-=$6
                    offset[k]+=$6
                }
                END {for(k in left) if(left[k]) exit 2}
            ' <(gzip -dc "$db/records.tsv.gz") -
        ;;
    build|check)
        replay=$(cd "${2:?replay directory}" && pwd)
        dir=$(dirname "$replay")
        bash "$here/stats.sh" "$replay" >&2
        work=$(mktemp -d "$dir/queue.XXXXXXXX")
        cd "$dir"
        awk -f "$db/index.awk" "$here/library.ir" *.ir *.unsupported *.refused aliases \
            "$replay/review" "$replay/rejected" | sort > "$work/records.tsv"
        awk 'BEGIN{OFS="\t"} NF!=3 || $3!="namespace" {exit 2}
            {print "deferred","namespace",$1,$2,"-","-"}' other | sort > "$work/deferred.tsv"
        # Include every original declaration exactly once. Synthetic keys
        # are checked separately against the derived environment stream.
        awk 'NR==FNR {if ($1=="declarations") n=$2;next}
            NF!=6 || seen[$3,$4]++ {exit 2}
            $4!~/^(GenericInt|GenericNat|GenericBool|GenericSet|IntervalInt)\./ {total++}
            END {if(!n || n!=total)exit 2}' counts FS='\t' "$work/records.tsv" "$work/deferred.tsv"
        cut -f1,2 "$work/records.tsv" "$work/deferred.tsv" |
            sort | uniq -c | awk 'BEGIN{OFS="\t"} {print $2,$3,$1}' > "$work/counts.tsv"
        hash=$(snapshot "$dir" | sha256sum | cut -d' ' -f1)
        printf '%s\n' "$hash" > "$work/snapshot.sha256"
        for f in records deferred; do
            gzip -n -9 < "$work/$f.tsv" > "$work/$f.tsv.gz"
        done
        files=(records.tsv.gz deferred.tsv.gz counts.tsv snapshot.sha256)
        if [[ $1 == check ]]; then
            verify
            for file in "${files[@]}"; do
                if [[ $file == *.gz ]]; then
                    gzip -dc "$db/$file" | cmp - "$work/${file%.gz}"
                else
                    cmp "$db/$file" "$work/$file"
                fi
            done
        else
            install_snapshot "$dir" "$hash"
            for file in "${files[@]}"; do cp "$work/$file" "$db/"; done
            (cd "$db" && sha256sum "${files[@]}" ../library.ir ../environments.sha256 > inputs.sha256)
        fi
        ;;
    plan)
        verify
        limit=${2:-128}
        [[ $limit =~ ^[1-9][0-9]{0,2}$ ]] || exit 2
        # Largest groups first. Emit retry arguments, never shell commands.
        gzip -dc "$db/records.tsv.gz" |
            awk -F '\t' '$1~/^(decode|translate|proof)$/ {print $1,$2,$5}' |
            sort | uniq -c | sort -k1,1nr -k2,4 |
            awk -v size="$limit" 'BEGIN{OFS="\t"} {
                for(i=0;i<$1;i+=size) print $2,$3,size,i,$4,($1-i<size?$1-i:size)
            }' ;;
    summary)
        awk '{n[$1]+=$3}END{for(k in n)print k,n[k]}' "$db/counts.tsv" | sort ;;
    query)
        # Exact byte limit is enforced by cppl-context. No statement text.
        offset=${3:-0}
        [[ $offset =~ ^[0-9]{1,8}$ ]] || exit 2
        gzip -dc "$db/records.tsv.gz" "$db/deferred.tsv.gz" |
            awk -F '\t' -v q="${2:?literal term}" -v offset="$offset" '
            index(tolower($0),tolower(q)) {
                if(++n>offset && n<=offset+12)print $1,$2,$3,$4
            } END{print n+0,"records";if(n>offset+12)print "Next page --offset",offset+12}' ;;
    gaps)
        verify
        load_snapshot
        single_gaps "${2:-}" "" | sort -k1,1nr -k2,3 | sed -n '1,12p' ;;
    retry|symbol)
        verify
        stage=${2:?stage or partition}
        reason=${3:?reason or symbol}
        limit=${4:-32}
        offset=${5:-0}
        [[ ($1 == symbol || $stage =~ ^(decode|translate|proof|review)$) &&
            $limit =~ ^[1-9][0-9]{0,2}$ && $offset =~ ^[0-9]{1,8}$ ]] || exit 2
        load_snapshot
        run=$(mktemp -d "$cache/retry.XXXXXXXX")
        cd "$run"
        echo "$run" >&2
        if [[ $1 == symbol ]]; then
            single_gaps "$stage" "$reason" | sort
        else
            gzip -dc "$db/records.tsv.gz" |
                awk -F '\t' -v stage="$stage" -v why="$reason" -v term="${6:-}" -v partition="${7:-}" '
                    $1==stage && $2==why && index($4,term) && (partition=="" || $5==partition)'
        fi | awk -v limit="$limit" -v off="$offset" 'NR>off && NR<=off+limit' > selected
        [[ -s selected ]] || fail 'no matching records'
        for family in "${families[@]}"; do : > "$family.ir"; done
        gzip -dc "$cache/$hash.ir.gz" | awk -F '\t' '
            NR==FNR {
                if ($5!~/^(stdlib|mathcomp|lean|bitvec|finset|fin|set|list|binary|interval|boolean|lattice)$/) exit 2
                wanted[($3=="lean"?"lean":"rocq"),$4]=$5; count++; next
            }
            ($2,$3) in wanted {print > (wanted[$2,$3] ".ir");delete wanted[$2,$3];count--}
            END{if(count)exit 2}' selected -
        bash "$here/propose.sh"
        wc -l selected candidates >&2
        if [[ -s candidates ]]; then
            bash "$root/tests/support/bounded.sh" bash "$here/reconstruct.sh" "$run"
        else
            echo "No translated candidates. See *.unsupported and *.refused." >&2
        fi ;;
    *) fail 'expected summary, plan, gaps, symbol, query, build, check, verify or retry' ;;
esac
