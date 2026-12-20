#!/usr/bin/env bash
# Independent replay of the archived proof terms. No compiler proof search.
set -euo pipefail
export LC_ALL=C
here=$(cd "$(dirname "$0")/.." && pwd)
[[ $# == 3 || $# == 4 ]] || { echo "general-evidence.sh RUN RECHECK OUT [UPSTREAM_ID]" >&2; exit 2; }
src=$(realpath -e "$1")
recheck=$(realpath -e "$2")
dir=$here/backlog/general/checks
(cd "$src" && sha256sum --quiet -c snapshot.sha256)
(cd "$dir" && sha256sum --quiet -c results.sha256)
cmp "$src/snapshot.sha256" "$dir/inputs.sha256"
mkdir "$3"
out=$(realpath -e "$3")
if [[ $# == 4 ]]; then
    key=$(gzip -dc "$dir/results.tsv.gz" | awk -F '\t' -v id="$4" '
        $1==id && $3=="replayed"{print $6; n++}
        END{if(n!=1)exit 2}')
    [[ $key =~ ^[0-9a-f]{64}$ ]]
    tar --no-same-owner --no-same-permissions -xJf "$dir/proofs.tar.xz" -C "$out" "proofs/$key/"
    printf '%s  %s\n' "$key" "$out/proofs/$key/batch.ev" | sha256sum --quiet -c -
    awk -F '\t' -v id="$4" '$1==id {print $2}' "$src/laws.tsv" > "$out/selected"
    test -s "$out/selected"
    grep -Fxq -f "$out/selected" "$out/proofs/$key/batch.cpp"
else
    tar --no-same-owner --no-same-permissions -xJf "$dir/proofs.tar.xz" -C "$out"
    bash "$here/native.sh" general-results verify "$src" "$dir" "$out"
fi
sha256sum "$recheck" > "$out/checker.sha256"
for batch in "$out"/proofs/*; do
    (
        cd "$batch"
        "$recheck" batch.ev > independent
        n=$(wc -l < names)
        grep -q "^cppl-recheck: $n proven assumption-free, 0 proven relative to trusted premises, 0 trusted, 0 rejected of $n obligations," independent
        awk -F"'" '/^PROVEN obligation .*: law proposition / {print $2}' independent | sort | cmp - names
    )
done
sha256sum --quiet -c "$out/checker.sha256"
printf 'Independent replay succeeded for %s evidence batches.\n' "$(find "$out/proofs" -name independent | wc -l)"
