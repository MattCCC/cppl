#!/usr/bin/env bash
# Join each family result to its D1 keys before it reaches deduplication.
set -euo pipefail
export LC_ALL=C
here=$(cd "$(dirname "$0")" && pwd)
family=${1:?family}
input=$(realpath "${2:?D1 input}")
[[ -e $input ]]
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
elif [[ -f $here/family-pins.tsv ]] &&
     pin=$(awk -F '\t' -v f="$family" '$1==f{print $2}' "$here/family-pins.tsv") &&
     [[ $pin =~ ^[0-9a-f]{64}$ && $(sort "$input" | sha256sum | cut -d' ' -f1) == "$pin" ]]; then
    # The same reference check as the full decoder, using a reviewed
    # namespace subset for offline clients. The runner rechecks its copy.
    source "$here/families/multiset/input.sh"
    here="$here/families/$family"
    decode_family "${family^}" "$pin" "$input" "$out"
    here=$(cd "$here/../.." && pwd)
else
    bash "$here/families/$family/run.sh" "$input" "$out"
fi
touch "$out/unsupported"
awk -F '\t' -v family="$family" -v err="$out/unsupported" -f "$here/direct.awk" -f "$here/family-check.awk" \
    "$input" "$out/origins.tsv" "$out/rejected.tsv" "$out/candidates.tsv" > "$out/checked"
sort "$out/checked"
