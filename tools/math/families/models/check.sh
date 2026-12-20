#!/usr/bin/env bash
# Run from the compiled Mathlib checkout with the pinned Lean on PATH.
set -euo pipefail
export LC_ALL=C
here=$(cd "$(dirname "$0")" && pwd)
[[ $(git rev-parse HEAD) == f897ebcf72cd16f89ab4577d0c826cd14afaafc7 ]]
git diff --quiet HEAD -- Mathlib Mathlib.lean lean-toolchain lake-manifest.json
[[ $(lean --githash) == 797c613eb9b6d4ec95db23e3e00af9ac6657f24b ]]
export LEAN_PATH
LEAN_PATH=$(lake env printenv LEAN_PATH)
lean -j 3 -DwarningAsError=true "$here/Collections.lean" | diff -u "$here/bridges.tsv" -
wc -l "$here/bridges.tsv"
