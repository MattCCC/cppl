#!/usr/bin/env bash
# Mutations have fresh file hashes. The relational checks must still fail.
set -euo pipefail
export LC_ALL=C
db=$(cd "$(dirname "$0")" && pwd)
work=$(mktemp -d "${1:?scratch}/recovery.XXXXXXXX")
bash "$db/check-recovery.sh"
cp "$db/recovery/"* "$work/"
cd "$work"
for attack in lost duplicate drift evidence repeated build; do
    cp "$db/recovery/"* .
    case $attack in
        lost|duplicate|drift|repeated)
            gzip -dc "$db/recovery/history.tsv.gz" | awk -F '\t' -v mode="$attack" '
                BEGIN{OFS=FS}
                NR==1 && mode=="lost"{next}
                NR==1 && mode=="duplicate"{print}
                $1==2 && !changed && mode=="drift"{$7=substr($7,2) substr($7,1,1);changed=1}
                $1==1 && !changed && mode=="repeated" && $13!="-"{row=$0;changed=1}
                {print}
                END{if(mode=="repeated"){sub(/^1\t/,"2\t",row);print row}}
            ' | gzip -n -9 > history.tsv.gz
            ;;
        evidence)
            gzip -dc "$db/recovery/outcomes.tsv.gz" | awk -F '\t' '
                BEGIN{OFS=FS}
                !changed && $12!="-"{changed=1;$12="-"}
                {print}' | gzip -n -9 > outcomes.tsv.gz
            ;;
        build)
            gzip -dc "$db/recovery/builds-by-law.tsv.gz" | awk -F '\t' '
                BEGIN{OFS=FS} NR==1{$3=0} {print}' | gzip -n -9 > builds-by-law.tsv.gz
            ;;
    esac
    sha256sum builds.tsv builds-by-law.tsv.gz history.tsv.gz input.sha256 library.sha256 \
        outcomes.tsv.gz counts.tsv selection.tsv > report.sha256
    if bash "$db/check-recovery.sh" . > "$attack.log" 2>&1; then
        echo "accepted recovery mutation $attack" >&2
        exit 1
    fi
done
echo "rejected six recovery ledger mutations"
