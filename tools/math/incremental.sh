#!/usr/bin/env bash
# Reuse whole replay groups only. A changed or removed statement invalidates
# its entire successful group. Publication always recompiles the full library.
set -euo pipefail
export LC_ALL=C
here=$(cd "$(dirname "$0")" && pwd)
input=$(cd "${1:?discovery directory}" && pwd)
prior=$(cd "${2:?prior replay directory}" && pwd)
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
awk -F '\t' 'FILENAME==ARGV[1] {gone[$0]=1;next}
    NF!=4 {exit 2}
    !(($2 FS $3 FS $4) in gone) {print}' removed "$prior/rejected" > retained/rejected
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
if [[ ! -s retained/review ]]; then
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
