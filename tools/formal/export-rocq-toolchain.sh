#!/bin/sh
# Export the already installed switch from the upstream Rocq image. Read
# opam metadata only; never resolve, download or compile packages here.
set -eu
[ "$#" -eq 1 ] || { echo "usage: $0 EMPTY_EXPORT_DIRECTORY" >&2; exit 2; }
here=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
. "$here/rocq-versions.sh"
case "$1" in /*) ;; *) echo 'An absolute export directory is required' >&2; exit 2 ;; esac
# The output is new and private to this build stage.
mkdir "$1"
out=$(cd "$1" && pwd -P)
prefix=$(opam var prefix)
[ -n "$prefix" ] && [ -d "$prefix" ] || { echo 'No installed upstream switch' >&2; exit 1; }
prefix=$(cd "$prefix" && pwd -P)
case "$prefix" in /*/.opam/*) ;; *)
    echo "Unexpected upstream switch layout: $prefix" >&2; exit 1 ;; esac
if [ ! -d "$prefix/.opam-switch" ] || [ ! -d "$prefix/lib" ] || [ ! -x "$prefix/bin/rocq" ]; then
    echo "Incomplete upstream switch: $prefix" >&2; exit 1
fi
packages=$(opam list --installed --columns=name,version --color=never)
for spec in "rocq-runtime:$CPPL_ROCQ_VERSION" "rocq-core:$CPPL_ROCQ_VERSION" "rocq-stdlib:$CPPL_ROCQ_STDLIB_VERSION"; do
    name=${spec%:*}; version=${spec#*:}
    printf '%s\n' "$packages" | awk -v n="$name" -v v="$version" '$1==n && $2==v { ok=1 } END { exit !ok }' || {
        echo "Upstream image lacks $name $version" >&2; exit 1;
    }
done
[ "$("$prefix/bin/ocamlc" -version)" = "$CPPL_ROCQ_OCAML_VERSION" ]
# Keep the prefix at its ORIGINAL absolute path: the OCaml compiler and
# findlib configuration may embed it. Copy the installed switch only, not
# opam's repository index, download cache or other switches.
mkdir -p "$out$(dirname "$prefix")" "$out/opt"
cp -a "$prefix" "$out$prefix"
# Source trees and build caches are not runtime inputs.
rm -rf "$out$prefix/.opam-switch/build" "$out$prefix/.opam-switch/sources"
ln -s "$prefix" "$out/opt/cppl-rocq"
chmod -R a+rX "$out"
printf 'Exported prebuilt Rocq %s / Stdlib %s from %s\n' "$CPPL_ROCQ_VERSION" "$CPPL_ROCQ_STDLIB_VERSION" "$prefix"
