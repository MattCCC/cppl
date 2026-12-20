#!/usr/bin/env bash
# Deterministic disjoint partitions. Each worker uses the standard proof path.
set -euo pipefail
export LC_ALL=C
here=$(cd "$(dirname "$0")" && pwd)
input=$(cd "${1:?candidate directory}" && pwd)
workers=${2:-2}
[[ $# -ge 1 && $# -le 3 ]] || { echo 'parallel.sh INPUT [WORKERS [BIN]]' >&2; exit 2; }
bin=$(realpath -e "${3:-$here/../../build/dev/bin}")
[[ -x $bin/cppl && -x $bin/cppl-recheck ]]
[[ $workers =~ ^[2-8]$ ]] || exit 2
[[ $(wc -l < "$input/candidates") -ge $workers ]] || exit 2
run=$(mktemp -d "$input/workers.XXXXXXXX")
echo "$run" >&2
cd "$run"
awk -v queue=duplicates -f "$here/header.awk" "$input/candidates" | cmp - "$input/candidates"
split -n "r/$workers" "$input/candidates" part-
pids=()
for file in part-??; do
    mkdir "$file.dir"
    mv "$file" "$file.dir/candidates"
    bash "$here/../../tests/support/bounded.sh" bash "$here/reconstruct.sh" "$file.dir" "$bin/cppl" "$bin/cppl-recheck" \
        > "$file.dir/log" 2>&1 &
    pids+=("$!")
done
failed=0
for pid in "${pids[@]}"; do
    wait "$pid" || failed=1
done
if ((failed)); then
    echo "incomplete replay, inspect $run/part-??.dir/log" >&2
    exit 1
fi
bash "$here/combine.sh" "$input" "$run"/part-??.dir/replay.*
