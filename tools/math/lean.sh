#!/usr/bin/env bash
# Run in a checkout with the pinned Lake packages and compiled Mathlib.
set -euo pipefail
export LC_ALL=C
here=$(cd "$(dirname "$0")" && pwd)
scratch=$(cd "${1:?scratch directory}" && pwd)
run=$(mktemp -d "$scratch/lean.XXXXXXXX")
[[ $(git rev-parse HEAD) == f897ebcf72cd16f89ab4577d0c826cd14afaafc7 ]]
git diff --quiet HEAD -- Mathlib Mathlib.lean lean-toolchain lake-manifest.json
[[ $(lean --githash) == 797c613eb9b6d4ec95db23e3e00af9ac6657f24b ]]
cp "$here/Extract.lean" "$run/"
lean -R "$run" -c "$run/Extract.c" "$run/Extract.lean"
leanc -O2 -o "$run/extract" "$run/Extract.c"
lake env "$run/extract"
