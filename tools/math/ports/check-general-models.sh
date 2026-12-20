#!/usr/bin/env bash
# Run in a compiled, pinned Mathlib checkout with its Lean on PATH.
set -euo pipefail
export LC_ALL=C
here=$(cd "$(dirname "$0")" && pwd)
[[ $(git rev-parse HEAD) == f897ebcf72cd16f89ab4577d0c826cd14afaafc7 ]]
git diff --quiet HEAD -- Mathlib Mathlib.lean lean-toolchain lake-manifest.json
[[ $(lean --githash) == 797c613eb9b6d4ec95db23e3e00af9ac6657f24b ]]
jobs=${CPPL_MATH_BUILD_JOBS:-2}
[[ $jobs =~ ^[1-9][0-9]?$ ]]
export LEAN_PATH="$(lake env printenv LEAN_PATH)"
lean -j "$jobs" "$here/GeneralModels.lean" | diff -u "$here/general-bridges.tsv" -
cat "$here/general-bridges.tsv"
