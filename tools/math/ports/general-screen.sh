#!/usr/bin/env bash
# Projection diagnostics and optional finite search. Never used as proof input.
set -euo pipefail
export LC_ALL=C
here=$(cd "$(dirname "$0")/.." && pwd)
[[ $# == 2 || $# == 3 ]] || { echo "general-screen.sh RUN OUT [cpu|compare|gpu]" >&2; exit 2; }
src=$(realpath -e "$1")
(cd "$src" && sha256sum --quiet -c snapshot.sha256)
mkdir "$2"
out=$(realpath -e "$2")
if [[ -n ${CPPL_MATH_BUILD:-} ]]; then
    export CPPL_MATH_BUILD=$(realpath -m "$CPPL_MATH_BUILD")
fi
if [[ -n ${CPPL_MATH_OPENCL_HEADERS:-} ]]; then
    export CPPL_MATH_OPENCL_HEADERS=$(realpath -e "$CPPL_MATH_OPENCL_HEADERS")
fi
awk -F '\t' 'NF!=2 || seen[$1]++ {exit 2} {print "lean\t" $0}' "$src/laws.tsv" |
    bash "$here/native.sh" lower "$out/unsupported" general > "$out/projected"
{ cut -f2 "$out/projected"; cut -f2 "$out/unsupported"; } | sort > "$out/accounted"
cut -f1 "$src/laws.tsv" | sort | cmp - "$out/accounted"
wc -l "$out/projected" "$out/unsupported"
if [[ $# == 3 ]]; then
    bash "$here/screen.sh" "$out/projected" "$out" "$3" 18 > "$out/screen-path"
fi
(cd "$src" && sha256sum --quiet -c snapshot.sha256)
cp "$src/snapshot.sha256" "$out/inputs.sha256"
(cd "$out" && sha256sum inputs.sha256 projected unsupported accounted > projection.sha256)
