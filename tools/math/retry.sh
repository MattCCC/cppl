#!/usr/bin/env bash
# Explore proof presentations in scratch space. No edits to selection or evidence.
set -euo pipefail
export LC_ALL=C
here=$(cd "$(dirname "$0")" && pwd)
root=$(cd "$here/../.." && pwd)
prior=$(cd "${1:?replay directory}" && pwd)
mode=${2:?logic, guard, conditional, disjunction, dual, quantified or ordered}
limit=${3:-128}
offset=${4:-0}
jobs=${CPPL_MATH_JOBS:-2}
[[ $limit =~ ^[1-9][0-9]{0,5}$ && $offset =~ ^(0|[1-9][0-9]{0,8})$ && $jobs =~ ^[1-8]$ ]] || exit 2
case "$mode" in
    logic) form=(-f "$here/proof-form.awk") ;;
    guard|conditional|disjunction|dual|quantified|ordered) form=(-v "$mode=1" -f "$here/guard-form.awk") ;;
    *) exit 2 ;;
esac
run=$(mktemp -d "$prior/retry.XXXXXXXX")
echo "$run"
cd "$run"
printf '%s\t%s\t%s\n' "$mode" "$limit" "$offset" > page.tsv
sort "$prior/../candidates" | cmp - "$prior/accounted"
{ cat "$prior/review"; cut -f2- "$prior/rejected"; } | sort | cmp - "$prior/accounted"
sort -cu "$prior/accounted"
bash "$here/render.sh" "$here/library.ir" "$run"
# Stable order independent of replay groups, worker count and completion order.
awk -F '\t' 'BEGIN{OFS=FS} NF!=4{exit 2}
    $1=="kernel-rejection"{print $2,$3,$4}' "$prior/rejected" |
    sort | awk -v n="$limit" -v start="$offset" 'NR>start && NR<=start+n' > original.tsv
# Run each source separately. Lean and Rocq may have the same abbreviated ID.
touch changed.tsv
for src in lean mathcomp stdlib; do
    awk -F '\t' -v src="$src" 'BEGIN{OFS=FS}$1==src{print $2,$3}' original.tsv |
        awk -v trial=1 "${form[@]}" |
        awk -v src="$src" '{print src "\t" $0}' >> changed.tsv
done
# Only retain rows whose prefix, including all hypotheses, is byte-identical.
awk -F '\t' '
    function prefix(s){if(!index(s," proves ("))exit 2;return substr(s,1,index(s," proves (")+8)}
    FILENAME==ARGV[1]{if(($1,$2) in pre)exit 2;pre[$1,$2]=prefix($3);next}
    NF!=3 || !(($1,$2) in pre) || pre[$1,$2]!=prefix($3){exit 2}
    {print;delete pre[$1,$2]}' original.tsv changed.tsv |
    awk -v queue=aliases -f "$here/header.awk" > candidates
count=$(wc -l < candidates)
touch aliases shortlist.tsv
if ((count==0)); then echo 'No changed candidates' >&2; exit 0; fi
if ((jobs==1 || count<jobs)); then
    bash "$root/tests/support/bounded.sh" bash "$here/reconstruct.sh" "$run" > log
    head -1 log > replay
else
    bash "$here/parallel.sh" "$run" "$jobs" > replay
fi
proof=$(cat replay)
filter() {
    awk -F '\t' 'FILENAME==ARGV[1]{keep[$1,$2]=1;next} ($1,$2) in keep' "$1" "$2"
}
filter "$proof/review" original.tsv > originals-passed.tsv
bash "$here/native.sh" shortlist original originals-passed.tsv "$here/local.txt" > original.ids 2> original.log
filter original.ids "$proof/review" | sort > changed-passed.tsv
bash "$here/native.sh" shortlist translated changed-passed.tsv "$here/local.txt" > shortlist.tsv 2> changed.log
wc -l original.tsv candidates "$proof/review" "$proof/rejected" shortlist.tsv >&2
