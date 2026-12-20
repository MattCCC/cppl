#!/usr/bin/env bash
# Run in the compiled upstream Mathlib checkout.
set -euo pipefail
here=$(cd "$(dirname "$0")/.." && pwd)
scratch=$(realpath -e "${1:?scratch directory}")
run=$(mktemp -d "$scratch/roles.XXXXXXXX")
[[ $(git rev-parse HEAD) == f897ebcf72cd16f89ab4577d0c826cd14afaafc7 ]]
git diff --quiet HEAD -- Mathlib Mathlib.lean lean-toolchain lake-manifest.json
[[ $(lean --githash) == 797c613eb9b6d4ec95db23e3e00af9ac6657f24b ]]
script=Roles
if [[ ${2:-} == --literals ]]; then script=Literals; fi
if [[ ${2:-} == --signatures ]]; then script=Signatures; fi
if [[ ${2:-} == --products ]]; then script=Products; fi
cp "$here/Extract.lean" "$here/ports/$script.lean" "$run/"
lean -R "$run" -o "$run/Extract.olean" "$run/Extract.lean" >&2
export LEAN_PATH="$run:$(lake env printenv LEAN_PATH)"
CPPL_OUTPUT="$run/roles" lean -R "$run" "$run/$script.lean" >&2
if [[ $script == Roles ]]; then
    cut -f3 "$scratch/math-public.ir" | cmp - <(cut -f1 "$run/roles")
fi
cat "$run/roles"
