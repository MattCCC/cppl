#!/usr/bin/env bash
# Optional sample search. Never used by a release or as proof evidence.
set -euo pipefail
export LC_ALL=C
here=$(cd "$(dirname "$0")" && pwd)
input=$(realpath -e "${1:?candidate TSV}")
work=$(mktemp -d "${2:?scratch directory}/screen.XXXXXXXX")
work=$(cd "$work" && pwd)
echo "$work" >&2
mode=${3:-cpu}
[[ $mode == cpu || $mode == gpu || $mode == compare ]] || exit 2
cd "$here/screen"
sha256sum < "$input" > "$work/input.sha256"
bash "$here/native.sh" screen-compile "$input" "$work" "${4:-14}" >&2
[[ -s $work/programs ]] || { echo "No supported scalar programs" >&2; exit 2; }
cc=${CC:-cc}
args=(-std=c17 -O3 -Wall -Wextra -Werror)
if [[ $mode != gpu ]]; then
    if ! "$cc" "${args[@]}" -fopenmp search.c -o "$work/cpu" 2> "$work/openmp.log"; then
        "$cc" "${args[@]}" search.c -o "$work/cpu"
    fi
    OMP_NUM_THREADS=${OMP_NUM_THREADS:-16} "$work/cpu" < "$work/programs" > "$work/cpu.tsv"
fi
if [[ $mode != cpu ]]; then
    if [[ -n ${CPPL_MATH_OPENCL_HEADERS:-} ]]; then args+=(-I "$CPPL_MATH_OPENCL_HEADERS"); fi
    "$cc" "${args[@]}" -DGPU search.c -l:libOpenCL.so.1 -o "$work/gpu"
    "$work/gpu" < "$work/programs" > "$work/gpu.tsv"
fi
if [[ $mode == compare ]]; then
    cmp "$work/cpu.tsv" "$work/gpu.tsv"
    mode=gpu
fi
bash "$here/native.sh" screen-report "$work" "$mode.tsv" > "$work/results"
cut -f1,2 "$input" | cmp - <(cut -f1,2 "$work/results")
sha256sum < "$input" | cmp - "$work/input.sha256"
sha256sum < "$work/results" > "$work/results.sha256"
cut -f3 "$work/results" | sort | uniq -c >&2
echo "$work"
