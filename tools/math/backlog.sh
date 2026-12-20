#!/usr/bin/env bash
# The queue is a work list. It never grants evidence or adds declarations.
set -euo pipefail
export LC_ALL=C
here=$(cd "$(dirname "$0")" && pwd)
root=$(cd "$here/../.." && pwd)
db=$here/backlog
cache=$root/tmp/math-backlog
families=(stdlib mathcomp lean finset bitvec list fin set binary interval boolean lattice maps dictionary multiset vector)
fail() { echo "$*" >&2; exit 2; }
snapshot() {
    local dir=$1
    (cd "$dir" && cat stdlib.ir mathcomp.ir lean.ir finset.ir bitvec.ir list.ir fin.ir set.ir binary.ir interval.ir boolean.ir lattice.ir maps.ir dictionary.ir multiset.ir vector.ir)
}
install_snapshot() {
    local dir=$1 path=$2 staging
    mkdir -p "$cache"
    staging=$(mktemp "$cache/records.XXXXXXXX")
    snapshot "$dir" | gzip -n -6 > "$staging"
    [[ $(gzip -dc "$staging" | sha256sum | cut -d' ' -f1) == "$path" ]] || fail 'snapshot mismatch'
    mv "$staging" "$cache/$path.ir.gz"
}
# The historical discovery predates the schema and recovery releases.
# Check additions against their release receipts before reconstructing its
# exact original library. A later selection must not erase a refusal.
discovery_library() {
    local manifest
    for manifest in release typed-release recovered accepted; do
        {
            awk -F '\t' 'NR==FNR{if(seen[$1]++)exit 2;next}
                $3 in seen {print;delete seen[$3]} END{if(length(seen))exit 2}' \
                "$here/ports/$manifest.tsv" "$here/library.ir"
            cat "$here/ports/$manifest.tsv"
        } | sha256sum | cmp - "$here/ports/$manifest.sha256"
    done
    awk -F '\t' 'FILENAME!=ARGV[ARGC-1]{if(added[$1]++)exit 2;next}
        !($3 in added)' "$here/ports"/{release,typed-release,recovered,accepted}.tsv "$here/library.ir"
}
verify() {
    (cd "$db" && awk '$2!="../library.ir"' inputs.sha256 | sha256sum --quiet -c -)
    discovery_library | sha256sum | cmp - <(awk '$2=="../library.ir"{print $1 "  -"}' "$db/inputs.sha256")
    (cd "$db/experiments" && sha256sum --quiet -c files.sha256)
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
dependency_gaps() {
    gzip -dc "$cache/$hash.ir.gz" |
        awk -v partition="$1" -v symbol="$2" -v width="${3:-1}" \
            -f "$db/gaps.awk" <(gzip -dc "$db/records.tsv.gz") -
}
materialize_selection() {
    for family in "${families[@]}"; do : > "$family.ir"; done
    gzip -dc "$cache/$hash.ir.gz" | awk -F '\t' -v families="${families[*]}" '
        BEGIN {
            n=split(families,names," ")
            for(i=1;i<=n;i++)valid[names[i]]=1
        }
        NR==FNR {
            if (!($5 in valid)) exit 2
            wanted[($3=="lean"?"lean":"rocq"),$4]=$5; count++; next
        }
        ($2,$3) in wanted {print > (wanted[$2,$3] ".ir");delete wanted[$2,$3];count--}
        END{if(count)exit 2}' selected -
    bash "$here/propose.sh"
}
case ${1:-summary} in
    batch)
        (cd "$db/batches" && sha256sum --quiet -c manifest)
        if [[ $# == 1 ]]; then
            cat "$db/batches/counts.tsv"
            exit 0
        fi
        [[ $# == 4 && $3 =~ ^[1-9][0-9]{0,4}$ && $4 =~ ^(0|[1-9][0-9]{0,6})$ ]] ||
            fail 'batch [RESULT LIMIT OFFSET]'
        gzip -dc "$db/batches/journal.tsv.gz" |
            awk -F '\t' -v reason="$2" -v limit="$3" -v offset="$4" '
                $9==reason && ++n>offset && n<=offset+limit{print $1 FS $2 FS $3 FS $4}
                END{if(n<=offset)exit 2}'
        ;;
    recovery)
        bash "$db/check-recovery.sh"
        if [[ $# == 1 ]]; then
            cat "$db/recovery/counts.tsv"
            exit 0
        fi
        [[ $# == 4 && $3 =~ ^[1-9][0-9]{0,4}$ && $4 =~ ^(0|[1-9][0-9]{0,6})$ ]] ||
            fail 'recovery [RESULT LIMIT OFFSET]'
        gzip -dc "$db/recovery/outcomes.tsv.gz" |
            awk -F '\t' -v reason="$2" -v limit="$3" -v offset="$4" '
                $7==reason && ++n>offset && n<=offset+limit{print $1 FS $3 FS $4}
                END{if(n<=offset)exit 2}'
        ;;
    proof-input)
        [[ $# == 2 ]] || fail 'proof-input NEW_DIRECTORY'
        verify
        load_snapshot
        mkdir "$2"
        cd "$2"
        gzip -dc "$db/records.tsv.gz" | awk -F '\t' '$1=="proof"' > selected
        test -s selected
        materialize_selection
        # Reject any dropped, repeated or cross-environment declaration.
        cut -f3,4 selected | sort > requested
        sort -cu requested
        awk -f "$here/direct.awk" -f "$db/index.awk" *.ir candidates > origins
        cut -f3,4 origins | sort | cmp - requested
        sha256sum selected requested origins candidates > input.sha256
        wc -l selected candidates
        ;;
    admission)
        dir=$db/general/admission
        bash "$here/ports/check-admission.sh"
        if [[ $# == 1 ]]; then
            gzip -dc "$dir/status.tsv.gz" | cut -f2 | sort | uniq -c
            exit 0
        fi
        [[ $# == 4 && $3 =~ ^[1-9][0-9]{0,4}$ && $4 =~ ^(0|[1-9][0-9]{0,6})$ ]] ||
            fail 'admission RESULT LIMIT OFFSET'
        file=status
        case $2 in cppl-syntax|kernel-rejection|resource-limit|cpp-semantic|unsupported-semantics) file=trial ;; esac
        gzip -dc "$dir/$file.tsv.gz" | awk -F '\t' -v key="$2" -v n="$3" -v start="$4" '
            $2==key && ++i>start && i<=start+n{print $1}
            END{if(i<=start)exit 2}'
        ;;
    correspondence)
        dir=$db/general/correspondence
        bash "$here/ports/check-correspond.sh"
        if [[ $# == 1 ]]; then
            cat "$dir/totals.tsv" "$dir/review-totals.tsv"
            exit 0
        fi
        [[ $# == 4 && $3 =~ ^[1-9][0-9]{0,4}$ && $4 =~ ^(0|[1-9][0-9]{0,6})$ ]] ||
            fail 'correspondence [RESULT LIMIT OFFSET]'
        gzip -dc "$dir/review.tsv.gz" |
            awk -F '\t' -v key="$2" -v n="$3" -v start="$4" '
                ($2==key || $3==key) && ++i>start && i<=start+n {print $1}
                END{if(i<=start)exit 2}'
        ;;
    general)
        dir=$db/general/checks
        (cd "$dir" && sha256sum --quiet -c results.sha256)
        cmp "$dir/inputs.sha256" "$db/general/snapshot.sha256"
        if [[ $# == 1 ]]; then
            cat "$dir/totals.tsv"
            exit 0
        fi
        [[ $# == 4 && $3 =~ ^[1-9][0-9]{0,4}$ && $4 =~ ^(0|[1-9][0-9]{0,6})$ ]] ||
            fail 'general [RESULT LIMIT OFFSET]'
        case $2 in
            replayed|kernel-rejection|resource-limit|cppl-syntax|cpp-semantic|unsupported-semantics) column=3 ;;
            draft-shape|published-shape|no-shape-match|unchecked) column=4 ;;
            *) fail 'unknown replay category, use general for counts or general.sh take for model dependencies' ;;
        esac
        gzip -dc "$dir/results.tsv.gz" |
            awk -F '\t' -v column="$column" -v key="$2" -v n="$3" -v start="$4" '
                NF!=7 || seen[$1]++ {exit 2}
                column==4 && $3!="replayed" {next}
                $column==key && ++i>start && i<=start+n {print $1}
                END{if(i<=start)exit 2}'
        ;;
    verify)
        verify
        bash "$db/check-recovery.sh"
        bash "$here/handoff.sh" coverage > /dev/null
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
        discovery_library > "$work/library.ir"
        awk -f "$here/direct.awk" -f "$db/index.awk" "$work/library.ir" *.ir *.unsupported *.refused aliases \
            "$replay/review" "$replay/rejected" | sort > "$work/records.tsv"
        awk 'BEGIN{OFS="\t"} NF!=3 || $3!="namespace" {exit 2}
            {print "deferred","namespace",$1,$2,"-","-"}' other | sort > "$work/deferred.tsv"
        # Include every original declaration exactly once. Synthetic keys
        # are checked separately against the derived environment stream.
        awk 'NR==FNR {if ($1=="declarations") n=$2;next}
            NF!=6 || seen[$3,$4]++ {exit 2}
            $4!~/^((Exposed|Rewritten)(Int|Nat|Bool)|LogicBool|NestedInt|NestedNat|NestedSet|NestedBool|GenericInt|GenericNat|GenericBool|GenericSet|IntervalInt)\./ {total++}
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
            (cd "$db" && {
                sha256sum "${files[@]}"
                sha256sum < "$work/library.ir" | awk '{print $1 "  ../library.ir"}'
                sha256sum ../environments.sha256
            } > inputs.sha256)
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
    coverage)
        verify
        load_snapshot
        gzip -dc "$db/records.tsv.gz" "$db/deferred.tsv.gz" |
            awk -f "$db/coverage.awk" <(gzip -dc "$cache/$hash.ir.gz") - | sort ;;
    query)
        # Exact byte limit is enforced by cppl-context. No statement text.
        offset=${3:-0}
        [[ $offset =~ ^[0-9]{1,8}$ ]] || exit 2
        gzip -dc "$db/records.tsv.gz" "$db/deferred.tsv.gz" |
            awk -F '\t' -v q="${2:?literal term}" -v offset="$offset" '
            index(tolower($0),tolower(q)) {
                if(++n>offset && n<=offset+12)print $1,$2,$3,$4
            } END{print n+0,"records";if(n>offset+12)print "Next page --offset",offset+12}' ;;
    survey-build|survey-check)
        input=$(cd "${2:?frontier directory}" && pwd)
        run=$(bash "$here/survey.sh" "$input")
        sha256sum < "$input/scalar.ir" | cut -d' ' -f1 > "$run/scalar.sha256"
        hash=$(cat "$run/scalar.sha256")
        if [[ $1 == survey-build ]]; then
            gzip -n -9 < "$run/queue.tsv" > "$run/survey.tsv.gz"
            cp "$run/survey.tsv.gz" "$run/scalar.sha256" "$db/"
            (cd "$db" && sha256sum survey.tsv.gz scalar.sha256 > survey.sha256)
            gzip -n -6 < "$input/scalar.ir" > "$cache/$hash.scalar.gz"
        else
            (cd "$db" && sha256sum --quiet -c survey.sha256)
            cmp "$db/scalar.sha256" "$run/scalar.sha256"
            gzip -dc "$db/survey.tsv.gz" | cmp - "$run/queue.tsv"
        fi
        echo "$run" ;;
    survey)
        (cd "$db" && sha256sum --quiet -c survey.sha256)
        if [[ $# == 1 ]]; then
            gzip -dc "$db/survey.tsv.gz" | cut -f1-3 | sort | uniq -c | sort -rn | sed -n '1,12p'
            exit 0
        fi
        limit=${4:-32}
        offset=${5:-0}
        [[ $limit =~ ^[1-9][0-9]{0,2}$ && $offset =~ ^[0-9]{1,8}$ ]] || exit 2
        hash=$(cat "$db/scalar.sha256")
        [[ $hash =~ ^[0-9a-f]{64}$ ]] || exit 2
        if [[ ! -f $cache/$hash.scalar.gz ]]; then
            dir=$(bash "$here/backlog.sh" frontier)
            gzip -n -6 < "$dir/scalar.ir" > "$cache/$hash.scalar.gz"
        fi
        [[ $(gzip -dc "$cache/$hash.scalar.gz" | sha256sum | cut -d' ' -f1) == "$hash" ]] || fail 'scalar snapshot mismatch'
        run=$(mktemp -d "$cache/scalar.XXXXXXXX")
        cd "$run"
        gzip -dc "$db/survey.tsv.gz" | awk -F '\t' -v why="$2" -v src="${3:-}" -v limit="$limit" -v off="$offset" -v token="${6:-}" '
            $2==why && (src=="" || $3==src) && (token=="" || token==$7) {if(++n>off && n<=off+limit)print}' > selected
        [[ -s selected ]] || fail 'no matching survey records'
        gzip -dc "$cache/$hash.scalar.gz" | awk -F '\t' '
            NR==FNR {wanted[($3=="lean"?"lean":"rocq"),$4]=1;next}
            ($2,$3) in wanted {print;delete wanted[$2,$3]}
            END{if(length(wanted))exit 2}' selected - > scalar.ir
        sha256sum scalar.ir > index.sha256
        bash "$here/survey.sh" "$run" ;;
    frontier)
        verify
        load_snapshot
        input=$(cd "${CPPL_MATH_INPUT:-$root/tmp/math-input}" && pwd)
        run=$(mktemp -d "$cache/frontier.XXXXXXXX")
        cd "$run"
        echo "$run"
        (cd "$input" && sha256sum --quiet -c "$here/environments.sha256")
        gzip -dc "$db/records.tsv.gz" "$db/deferred.tsv.gz" > queue
        gzip -dc "$cache/$hash.ir.gz" |
            awk -f "$here/direct.awk" -f "$db/frontier.awk" queue - "$input/math-rocq.ir" "$input/math-boot.ir" "$input/math-public.ir"
        cut -f1-4 frontier.tsv | sort | uniq -c | sort -rn > groups
        awk -F '\t' '{n[$1,$3]++} END{for(k in n){split(k,a,SUBSEP);print a[1],a[2],n[k]}}' frontier.tsv |
            sort >&2
        sha256sum frontier.tsv scalar.ir groups > index.sha256
        ;;
    gaps)
        [[ ${3:-1} =~ ^[1-4]$ ]] || exit 2
        verify
        load_snapshot
        dependency_gaps "${2:-}" "" "${3:-1}" | sort -k1,1nr -k2,3 | sed -n '1,12p' ;;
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
            dependency_gaps "$stage" "$reason" | sort
        else
            gzip -dc "$db/records.tsv.gz" |
                awk -F '\t' -v stage="$stage" -v why="$reason" -v term="${6:-}" -v partition="${7:-}" '
                    $1==stage && $2==why && index($4,term) && (partition=="" || $5==partition)'
        fi | awk -v limit="$limit" -v off="$offset" 'NR>off && NR<=off+limit' > selected
        [[ -s selected ]] || fail 'no matching records'
        materialize_selection
        wc -l selected candidates >&2
        if [[ -s candidates ]]; then
            bash "$root/tests/support/bounded.sh" bash "$here/reconstruct.sh" "$run"
        else
            echo "No translated candidates. See *.unsupported and *.refused." >&2
        fi ;;
    *) fail 'expected summary, plan, frontier, survey, survey-build, survey-check, gaps, symbol, query, build, check, verify or retry' ;;
esac
