#!/usr/bin/env bash
# Cross-check the archived decisions, not a shortcut for the kernel.
set -euo pipefail
export LC_ALL=C
root=$(cd "$(dirname "$0")/../../.." && pwd)
cd "$root"
base=tools/math/backlog/general
dir=$base/admission
(cd "$dir" && sha256sum --quiet -c admission.sha256)
sha256sum --quiet -c "$dir/inputs.sha256"
(cd "$base/correspondence" && sha256sum --quiet -c comparison.sha256 review.sha256)
for input in "$dir"/{status,trial}.tsv.gz "$base/correspondence/outcomes.tsv.gz"; do gzip -t "$input"; done
awk -F '\t' '
    FILENAME==ARGV[1] {
        if(NF!=7 || $1 in receipt)exit 2
        if($6=="defeq" || $6=="transport")receipt[$1]=$2
        next
    }
    FILENAME==ARGV[2] {
        if(NF!=3 || !($1 in receipt) || receipt[$1]!=$3 || $1 in trial)exit 2
        trial[$1]=$2; next
    }
    FILENAME==ARGV[3] {
        if(NF!=3 || $1 in selected || trial[$1]!="replayed")exit 2
        selected[$1]=1; next
    }
    {
        if(NF!=3 || !($1 in receipt) || $3!=receipt[$1])exit 2
        if(($2=="published")!=($1 in selected))exit 2
        if($2=="published")n++
        delete receipt[$1]
        delete selected[$1]
    }
    END{if(!n || length(receipt) || length(selected))exit 2}
' <(gzip -dc "$base/correspondence/outcomes.tsv.gz") <(gzip -dc "$dir/trial.tsv.gz") \
    tools/math/ports/typed-release.tsv <(gzip -dc "$dir/status.tsv.gz")
