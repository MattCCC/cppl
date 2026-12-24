#!/usr/bin/env bash
# Expand the small follow-up ledger into a complete scheduling index.
set -euo pipefail
export LC_ALL=C
here=$(cd "$(dirname "$0")" && pwd)
db=$(cd "${1:-$here/../backlog/batches}" && pwd -P)
cd "$db"
sha256sum --quiet -c manifest
gzip -dc keys.gz | awk -F '\t' 'BEGIN{OFS=FS}
    FILENAME==ARGV[1] {
        if(NF!=12 || seen[$1,$2]++ || $9~/^(published|selected|unchanged)$/)exit 2
        for(i=11;i<=12;i++)if(length($i)!=64 || $i~/[^a-f0-9]/)exit 2
        print $1,$2,$11,$12;next
    }
    !(($1,$2) in seen){print}' update.tsv - | sort | gzip -n -9
