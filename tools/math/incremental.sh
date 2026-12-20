#!/usr/bin/env bash
# Reuse whole replay groups only. A changed or removed statement invalidates
# its entire successful group. Publication always recompiles the full library.
set -euo pipefail
export LC_ALL=C
here=$(cd "$(dirname "$0")" && pwd)
input=$(cd "${1:?discovery directory}" && pwd)
prior=$(cd "${2:?prior replay directory}" && pwd)
(( $# <= 3 )) || exit 2
# An independently attempted delta can be supplied for diagnostic indexing
# only. This never updates publication inputs, checks or proof evidence.
prepared=
if [[ -n ${CPPL_MATH_DELTA_REPLAY:-} ]]; then
    prepared=$(cd "$CPPL_MATH_DELTA_REPLAY" && pwd)
    (( $# == 2 )) || exit 2
fi
retry=/dev/null
if (( $# == 3 )); then
    retry=$(realpath -e "$3")
    [[ -s $retry && -f $retry ]] || exit 2
fi
run=$(mktemp -d "$input/incremental.XXXXXXXX")
echo "$run" >&2
cd "$run"
awk -v queue=duplicates -f "$here/header.awk" "$input/candidates" | cmp - "$input/candidates"
mkdir retained delta
sort "$prior/checked" | cmp - "$prior/accounted"
{ cat "$prior/review"; cut -f2- "$prior/rejected"; } | sort | cmp - "$prior/accounted"
cat "$prior"/group-*.work/pending | cmp - "$prior/review"
sort -cu "$prior/accounted"
sort "$input/candidates" > current
sort -cu current
comm -23 "$prior/accounted" current > removed
touch retained/review retained/rejected
# Diagnostics are hints for retry only. Never convert one to a success.
# Optional source + ID pairs force fresh attempts at previous failures.
# Fail on stale IDs rather than silently dropping a requested retry.
awk -F '\t' 'FILENAME==ARGV[1] {gone[$0]=1;next}
    FILENAME==ARGV[2] {
        if(NF!=2 || !$1 || !$2 || force[$1,$2]++)exit 2
        next
    }
    NF!=4 {exit 2}
    ($2,$3) in force {delete force[$2,$3];next}
    !(($2 FS $3 FS $4) in gone) {print}
    END{for(k in force)exit 2}' removed "$retry" "$prior/rejected" > retained/rejected
for group in "$prior"/group-*.work; do
    [[ -s $group/pending ]] || continue
    sort "$group/pending" > sorted
    comm -12 sorted removed > changed
    [[ ! -s changed ]] || continue
    cut -f3 "$group/pending" | cmp - "$group/batch.cpp"
    origin=$(realpath -e "$group")
    ln -s "$origin" "retained/${group##*/}"
    cat "$group/pending" >> retained/review
done
{ cat retained/review; cut -f2- retained/rejected; } > retained/checked
sort retained/checked > retained/accounted
comm -23 current retained/accounted > delta/candidates
if (( $# == 3 )); then
    cut -f1,2 delta/candidates | sort -u > delta/ids
    comm -23 <(sort "$retry") delta/ids > delta/missing
    [[ ! -s delta/missing ]] || exit 2
fi
wc -l retained/checked delta/candidates >&2
jobs=${CPPL_MATH_JOBS:-1}
[[ $jobs =~ ^[1-8]$ ]] || exit 2
replay_changed() {
    local dir=$1
    if ((jobs>1 && $(wc -l < "$dir/candidates")>=jobs)); then
        bash "$here/parallel.sh" "$dir" "$jobs"
    else
        bash "$here/../../tests/support/bounded.sh" bash "$here/reconstruct.sh" "$dir" > "$run/replay.log"
        head -1 "$run/replay.log"
    fi
}
if [[ -n $prepared ]]; then
    [[ -s retained/review && -s delta/candidates ]] || exit 2
    cmp delta/candidates "$prepared/accounted"
    for group in "$prepared"/group-*.work; do
        [[ -s $group/pending ]] || continue
        cut -f3 "$group/pending" | cmp - "$group/batch.cpp"
    done
    bash "$here/combine.sh" "$input" retained "$prepared"
elif [[ ! -s retained/review ]]; then
    replay_changed "$input"
elif [[ ! -s delta/candidates ]]; then
    cmp current retained/accounted
    # stats.sh and select.sh resolve discovery inputs via the parent.
    output=$(mktemp -d "$input/replay.XXXXXXXX")
    mv retained/* "$output/"
    echo "$output"
else
    changed=$(replay_changed "$run/delta")
    bash "$here/combine.sh" "$input" retained "$changed"
fi
