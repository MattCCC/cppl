#!/usr/bin/env bash
# Check the archived join only. Regenerate proof terms with correspond.sh.
set -euo pipefail
export LC_ALL=C
root=$(cd "$(dirname "$0")/../../.." && pwd)
cd "$root"
db=tools/math/backlog/general
dir=$db/correspondence
(cd "$db/checks" && sha256sum --quiet -c results.sha256)
cmp "$db/snapshot.sha256" "$db/checks/inputs.sha256"
(cd "$dir" && sha256sum --quiet -c comparison.sha256 review.sha256)
sha256sum --quiet -c "$dir/inputs.sha256" "$dir/review-inputs.sha256"
printf '%s\n' 'axiom Classical.choice' 'axiom Quot.sound' 'axiom propext' | cmp - "$dir/lean-axioms"

# Require every accepted target once, in order, even when no Lean proof
# could be constructed. Check all three digests and both summary tables.
gzip -dc "$db/checks/results.tsv.gz" |
    awk -F '\t' 'NF!=7 || seen[$1]++ {exit 2}
        $3=="replayed"{print $1 FS $2 FS $4 FS $6}' |
    cmp - <(gzip -dc "$dir/outcomes.tsv.gz" | cut -f1-4)
gzip -dc "$dir/outcomes.tsv.gz" | awk -F '\t' '
    NF!=7 || seen[$1]++ {exit 2}
    {for(i=2;i<=5;i++)if(i!=3 && (length($i)!=64 || $i~/[^a-f0-9]/))exit 2}
    $6=="defeq" || $6=="transport" {if($7=="-")exit 2; n++}
    {c[$3 FS $6]++}
    END {
        if(!NR)exit 2
        for(i in c)print i FS c[i]
        print "total" FS "compared" FS NR
        print "total" FS "confirmed" FS n+0
    }' | sort | cmp - "$dir/totals.tsv"
gzip -dc "$dir/review.tsv.gz" | cut -f1,2 | cmp - <(gzip -dc "$dir/outcomes.tsv.gz" | cut -f1,6)
gzip -dc "$dir/review.tsv.gz" | awk -F '\t' '
    NF!=7 || seen[$1]++ {exit 2}
    ($2=="defeq" || $2=="transport") != ($3!="unconfirmed") {exit 2}
    $3=="review" && ($4!="review" || $6!="review") {exit 2}
    {c[$3]++}
    END {for(i in c)print i FS c[i]}' | sort | cmp - "$dir/review-totals.tsv"
