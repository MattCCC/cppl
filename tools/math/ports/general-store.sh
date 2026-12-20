#!/usr/bin/env bash
# No proof status is serialized. All offsets are bytes in the original files.
set -euo pipefail
export LC_ALL=C
here=$(cd "$(dirname "$0")" && pwd)
[[ $# == 3 ]] || { echo "general-store.sh pack RUN ARCHIVE | open ARCHIVE RUN" >&2; exit 2; }
src=$(realpath -e "$2")
mkdir "$3"
dest=$(realpath -e "$3")
case $1 in
    pack)
        cd "$src"
        sha256sum --quiet -c snapshot.sha256
        cp counts.tsv gaps.tsv dependencies.tsv snapshot.sha256 "$dest"
        awk -v mode=pack -f "$here/general-pack.awk" index.tsv | xz -T1 -5 -c > "$dest/catalog.tsv.xz"
        cd "$dest"
        gzip -n -9 dependencies.tsv
        sha256sum catalog.tsv.xz dependencies.tsv.gz counts.tsv gaps.tsv snapshot.sha256 > archive.sha256
        ;;
    open)
        (cd "$src" && sha256sum --quiet -c archive.sha256)
        cd "$dest"
        cp "$src/counts.tsv" "$src/gaps.tsv" .
        gzip -dc "$src/dependencies.tsv.gz" > dependencies.tsv
        xz -dc "$src/catalog.tsv.xz" | awk -v mode=open -f "$here/general-pack.awk"
        bash "$here/general.sh" audit .
        cmp "$src/snapshot.sha256" snapshot.sha256
        ;;
    *) exit 2 ;;
esac
