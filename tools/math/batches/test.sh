#!/usr/bin/env bash
# Alter one relationship at a time and refresh all local checksums.
set -euo pipefail
export LC_ALL=C
here=$(cd "$(dirname "$0")" && pwd)
db=$here/../backlog/batches
work=$(mktemp -d "${1:?scratch directory}/batch-test.XXXXXXXX")
bash "$here/check.sh" "$work"
cd "$work"
for attack in lost duplicate drift retry evidence probe; do
    cp "$db"/* .
    file=journal.tsv
    case $attack in
        drift) file=keys ;;
        retry|evidence) file=attempts.tsv ;;
        probe) file=probes.tsv ;;
    esac
    gzip -dc "$db/assessment.gz" > assessed
    gzip -dc "$db/$file.gz" | awk -F '\t' -v mode="$attack" '
        BEGIN{OFS=FS}
        FILENAME==ARGV[1]{assessed[$1,$2];next}
        FNR==1 && mode=="lost"{next}
        FNR==1 && mode=="duplicate"{print}
        mode=="drift" && !changed && ($1,$2) in assessed {
            $4=substr($4,1,63) (substr($4,64)=="a"?"b":"a");changed=1
        }
        mode=="retry" && $3=="slow" && !changed{changed=1;next}
        mode=="evidence" && $4=="replayed" && !changed{$4="kernel-rejection";changed=1}
        mode=="probe" && $3=="contradictory" && !changed{$3="unknown";changed=1}
        {print}' assessed - | gzip -n -9 > "$file.gz"
    if cmp -s "$db/$file.gz" "$file.gz"; then exit 2; fi
    gzip -dc keys.gz > keys
    gzip -dc journal.tsv.gz | cut -f1-8 > plan.tsv
    gzip -dc journal.tsv.gz | cut -f9 | sort | uniq -c | awk '{print $2 "\t" $1}' > counts.tsv
    gzip -dc attempts.tsv.gz > attempts.tsv
    { sha256sum discovery.sha256 library.sha256 keys plan.tsv; tail -3 "$db/schedule.sha256"; } > schedule.sha256
    { sha256sum attempts.tsv; sed -n '2,4p' "$db/screen.sha256"; sha256sum checked-bin.sha256 keys.gz; } > screen.sha256
    awk '{print $2}' "$db/manifest" | xargs sha256sum > manifest
    if bash "$here/check.sh" . . > "$attack.log" 2>&1; then
        echo "accepted mutation $attack" >&2
        exit 1
    fi
done
echo 'rejected six batch ledger mutations'
