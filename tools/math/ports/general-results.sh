#!/usr/bin/env bash
# Join disjoint batches and failed-only retries to the exact current text.
# Recheck emitted evidence without invoking proof search again.
set -euo pipefail
export LC_ALL=C
here=$(cd "$(dirname "$0")/.." && pwd)
[[ $# -ge 5 ]] || { echo "general-results.sh RUN PROJECTION RECHECK OUT TRIAL..." >&2; exit 2; }
src=$(realpath -e "$1")
projection=$(realpath -e "$2")
recheck=$(realpath -e "$3")
mkdir "$4"
out=$(realpath -e "$4")
shift 4
(cd "$src" && sha256sum --quiet -c snapshot.sha256)
(cd "$projection" && sha256sum --quiet -c projection.sha256)
cmp "$src/snapshot.sha256" "$projection/inputs.sha256"
cp "$src/snapshot.sha256" "$out/inputs.sha256"
for job in "$@"; do
    if [[ -f $job/completed.sha256 ]]; then
        (cd "$job" && sha256sum --quiet -c completed.sha256)
    fi
    (cd "$job" && sha256sum --quiet -c binaries.sha256)
done
mkdir "$out/published"
bash "$here/render.sh" "$here/library.ir" "$out/published"
diff -qr --exclude='*.md' --exclude=third_party "$out/published/math" "$here/../../stdlib/include/cppl/math"
bash "$here/native.sh" general-results "$src" "$projection/projected" "$out/published/laws" "$out" "$@"
cd "$out"
sha256sum "$recheck" > checker.sha256
shopt -s nullglob
for batch in proofs/*; do
    (
        cd "$batch"
        "$recheck" batch.ev > replay
        n=$(wc -l < names)
        grep -q "^cppl-recheck: $n proven assumption-free, 0 proven relative to trusted premises, 0 trusted, 0 rejected of $n obligations," replay
        awk -F"'" '/^PROVEN obligation .*: law proposition / {print $2}' replay | sort | cmp - names
    )
done
sha256sum --quiet -c checker.sha256
# Deterministic local proof pack. Older batches can contain superseded
# names. Only exact rows in results.tsv belong to the current snapshot.
tar -cf - --sort=name --mtime=@0 --owner=0 --group=0 --numeric-owner --mode='u=rwX,go=rX' proofs |
    xz -T1 -4 -c > proofs.tar.xz
cut -d' ' -f1 checker.sha256 > checker
gzip -n -9 -c results.tsv > results.tsv.gz
sha256sum inputs.sha256 checker results.tsv.gz totals.tsv proofs.tar.xz > results.sha256
cat totals.tsv
