#!/usr/bin/env bash
# Deterministic corpus mutation for both authenticated D1 readers. The
# original records are also decoded in reverse order to detect state leaks.
set -euo pipefail
export LC_ALL=C
here=$(cd "$(dirname "$0")" && pwd)
root=$(cd "$here/../../../.." && pwd)
mkdir -p "$root/tmp/families"
work=$(mktemp -d "$root/tmp/families/mutations.XXXXXXXX")
echo "$work"
export CPPL_MATH_INPUT=$work
family=$1
[[ $family == vector || $family == multiset ]]
cp "$2" "$work/math-public.ir"
cd "$work"
bash "$here/../$family/run.sh" math-public.ir direct
tac math-public.ir > reversed
bash "$here/../$family/run.sh" reversed reverse
for name in candidates origins rejected; do
    tac "reverse/$name.tsv" | cmp - "direct/$name.tsv"
done
awk -F '\t' 'BEGIN{OFS=FS}
    {
        p=1+(NR*137)%length($5)
        if(NR%5==0)$5=substr($5,1,p-1)
        if(NR%5==1)$5=substr($5,1,p) " v:999 " substr($5,p+1)
        if(NR%5==2)$5=substr($5,1,p-1) sprintf("%c",0) substr($5,p+1)
        if(NR%5==3)$6=$6 ",Unknown"
        if(NR%5==4)$7=$7 ",Unknown"
        print
    }' math-public.ir > malformed
bash "$here/../$family/run.sh" malformed failed
[[ ! -s failed/origins.tsv && ! -s failed/candidates.tsv ]]
cut -f1 failed/rejected.tsv | cmp - <(cut -f3 math-public.ir)
