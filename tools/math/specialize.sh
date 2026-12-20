#!/usr/bin/env bash
# Run from a compiled, pinned Mathlib checkout. Output is a separate D1 stream.
set -euo pipefail
export LC_ALL=C
here=$(cd "$(dirname "$0")" && pwd)
script=Specialize.lean
export CPPL_BOOLEAN=0 CPPL_LATTICE=0 CPPL_NESTED=0 CPPL_EXPOSE=0 CPPL_REWRITE=0
case ${2:-arithmetic} in
    arithmetic) export CPPL_INTERVALS=0 ;;
    nested) export CPPL_INTERVALS=0 CPPL_NESTED=1 ;;
    nested-boolean) export CPPL_INTERVALS=0 CPPL_NESTED=1 CPPL_BOOLEAN=1 ;;
    nested-lattice) export CPPL_INTERVALS=0 CPPL_NESTED=1 CPPL_LATTICE=1 ;;
    logic) script=Logic.lean ;;
    exposed) export CPPL_EXPOSE=1 ;;
    rewritten) export CPPL_REWRITE=1 ;;
    lattice) export CPPL_INTERVALS=0 CPPL_LATTICE=1 ;;
    boolean) export CPPL_INTERVALS=0 CPPL_BOOLEAN=1 ;;
    intervals) export CPPL_INTERVALS=1 ;;
    *) exit 2 ;;
esac
scratch=$(cd "${1:?scratch directory}" && pwd)
run=$(mktemp -d "$scratch/specialize.XXXXXXXX")
[[ $(git rev-parse HEAD) == f897ebcf72cd16f89ab4577d0c826cd14afaafc7 ]]
git diff --quiet HEAD -- Mathlib Mathlib.lean lean-toolchain lake-manifest.json
[[ $(lean --githash) == 797c613eb9b6d4ec95db23e3e00af9ac6657f24b ]]
cp "$here/Extract.lean" "$here/$script" "$run/"
lean -R "$run" -o "$run/Extract.olean" "$run/Extract.lean"
export LEAN_PATH="$run:$(lake env printenv LEAN_PATH)"
CPPL_OUTPUT="$run/records" lean -R "$run" "$run/$script" >&2
cat "$run/records"
