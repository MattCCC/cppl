#!/usr/bin/env bash
# Only compare actual candidates. An equivalent conclusion under different
# hypotheses must remain eligible for review.
set -euo pipefail
export LC_ALL=C
here=$(cd "$(dirname "$0")" && pwd)
input=$(cd "${1:?discovery directory}" && pwd)
work=$(mktemp -d "$input/shortlist-test.XXXXXXXX")
cd "$work"
awk -F '\t' 'BEGIN{OFS=FS}
    $2=="Nat.le_sub_iff_add_le" || $2=="Nat.sub_lt_sub_iff_right" {
        print $2,$3 > "base"; base++
    }
    $2=="MC.leq_subRL" || $2=="MC.ltn_sub2rE" || $2=="MC.leq_psubRL" {
        print > "review"; rows++
    }
    END{if(base!=2 || rows!=3)exit 2}' "$input/candidates"
node "$here/shortlist.mjs" base review > result 2> counts
printf 'mathcomp\tMC.leq_psubRL\n' | cmp - result
grep -q '"equivalent":2' counts
