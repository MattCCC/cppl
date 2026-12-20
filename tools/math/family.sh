#!/usr/bin/env bash
# Join each family result to its D1 keys before it reaches deduplication.
set -euo pipefail
export LC_ALL=C
here=$(cd "$(dirname "$0")" && pwd)
family=${1:?family}
input=$(realpath -e "${2:?D1 input}")
out=${3:?output directory}
case "$family" in
    dictionary|vector|multiset) ;;
    *) exit 2 ;;
esac
[[ ! -e $out ]] || exit 2
if [[ $family == dictionary ]]; then
    mkdir "$out"
    touch "$out"/{candidates,origins,rejected}.tsv
    awk -v dir="$out" -F '\t' -f "$here/direct.awk" -f "$here/dictionary.awk" "$input"
else
    bash "$here/families/$family/run.sh" "$input" "$out"
fi
touch "$out/unsupported"
awk -F '\t' -v externalFamily=1 -v family="$family" -v err="$out/unsupported" -f "$here/direct.awk" -f "$here/family-check.awk" \
    "$input" "$out/origins.tsv" "$out/rejected.tsv" "$out/candidates.tsv" > "$out/checked"
sort "$out/checked"
