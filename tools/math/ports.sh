#!/usr/bin/env bash
# Bulk porting is deliberately independent of proof search and publication.
set -euo pipefail
export LC_ALL=C
here=$(cd "$(dirname "$0")" && pwd)
db=$here/backlog/ports
case ${1:-} in
    build)
        input=$(realpath -e "${2:?pinned input directory}")
        work=${3:?scratch parent}
        mkdir -p "$work"
        run=$(mktemp -d "$(realpath -e "$work")/ports.XXXXXXXX")
        echo "$run"
        jobs=${CPPL_MATH_JOBS:-4}
        [[ $jobs =~ ^[1-8]$ ]] || exit 2
        # discover checks every environment digest before partitioning.
        bash "$here/discover.sh" "$input" --partitions > "$run/discovery"
        bash "$here/ports/attach.sh" "$input" "$run/roles"
        bash "$here/native.sh" build "$input" "$run/dag" "$run/roles" "$jobs" &
        pid=$!
        failed=0
        bash "$here/ports/first.sh" "$(cat "$run/discovery")" "$run/first" || failed=1
        wait "$pid" || failed=1
        (( failed == 0 )) || exit 2
        (cd "$input" && sha256sum --quiet -c "$here/environments.sha256")
        bash "$here/ports/assemble.sh" "$run" >&2
        ;;
    locate)
        # Match the tracked queue rather than selecting a run by timestamp.
        for run in "${2:-$here/../../tmp/math-ports}"/ports.*; do
            [[ -f $run/shards.sha256 && -s $run/content.sha256 && -s $run/queue.tsv.gz ]] || continue
            if cmp -s "$db/queue.tsv.gz" "$run/queue.tsv.gz"; then
                realpath -e "$run"
                exit 0
            fi
        done
        echo 'No local run matches the tracked port queue' >&2
        exit 1
        ;;
    enrich)
        run=$(realpath -e "${2:?complete run}")
        details=$(realpath -e "${3:?directory with both supplementary exports}")
        input=$(realpath -e "${4:?environment directory}")
        (cd "$input" && head -3 "$here/environments.sha256" | sha256sum --quiet -c -)
        (cd "$run" && sha256sum --quiet -c content.sha256)
        node "$here/ports/details.mjs" "$run" "$details" "$input"
        ;;
    snapshot|compare)
        run=$(realpath -e "${2:?complete port run}")
        (cd "$run" && sha256sum --quiet -c content.sha256 && sha256sum --quiet -c shards.sha256)
        if [[ $1 == snapshot ]]; then mkdir -p "$db"; fi
        for item in queue.tsv.gz counts.tsv symbols.tsv families aliases.tsv; do
            if [[ $1 == snapshot ]]; then
                if [[ $item == *.gz ]]; then
                    cp "$run/$item" "$db/$item"
                else
                    gzip -n -6 < "$run/$item" > "$db/$item.gz"
                fi
            else
                cmp "$run/${item%.gz}" <(gzip -dc "$db/${item%.gz}.gz")
            fi
        done
        if [[ $1 == snapshot ]]; then
            (cd "$db" && sha256sum *.gz ../../ports/*.roles.gz ../../ports/roles.sha256 \
                ../../environments.sha256 ../records.tsv.gz ../deferred.tsv.gz > snapshot.sha256)
        fi
        (cd "$db" && sha256sum --quiet -c snapshot.sha256)
        ;;
    counts|symbols|families)
        limit=${2:-15}
        [[ $limit =~ ^[1-9][0-9]{0,2}$ ]] || exit 2
        item=$1.tsv
        if [[ $1 == families ]]; then item=families; fi
        gzip -dc "$db/$item.gz" | awk -v n="$limit" 'NR<=n{print substr($0,1,160)}'
        ;;
    find)
        gzip -dc "$db/queue.tsv.gz" | awk -F '\t' -v q="${2:?literal key fragment}" '
          index($2,q) {if(++n<=12)print $1,substr($2,1,108),$3,$4,$5}
          END{print n+0,"matches"}'
        ;;
    take)
        shift
        node "$here/ports/take.mjs" "$@"
        ;;
    *) echo "usage: ports.sh build|locate|enrich|snapshot|compare|counts|symbols|families|find|take" >&2; exit 2 ;;
esac
