#!/usr/bin/env bash
# Independent Lean origin check. This never contributes C++L proof evidence.
set -euo pipefail
export LC_ALL=C
here=$(cd "$(dirname "$0")" && pwd)
root=$(cd "$here/../../../.." && pwd)
mkdir -p "$root/tmp/families"
work=$(mktemp -d "$root/tmp/families/lean.XXXXXXXX")
echo "$work"
export PATH="$root/tmp/lean-4.24.0-linux/bin:$PATH"
cd "$root/tmp/lean-mathlib"
[[ $(git rev-parse HEAD) == f897ebcf72cd16f89ab4577d0c826cd14afaafc7 ]]
git diff --quiet HEAD -- Mathlib Mathlib.lean lean-toolchain lake-manifest.json
[[ $(lean --githash) == 797c613eb9b6d4ec95db23e3e00af9ac6657f24b ]]
lean -R "$here/../.." -o "$work/Extract.olean" "$here/../../Extract.lean"
export CPPL_FAMILY_REPLAY=$work/replayed.ir
LEAN_PATH="$work:$(lake env printenv LEAN_PATH)" lean "$here/Replay.lean" > "$work/log" 2>&1
public=${CPPL_MATH_INPUT:-$root/tmp/math-input}/math-public.ir
grep -aE $'^D1\tlean\t(Multiset|Vector)\\.' "$public" > "$work/supplied.ir"
cmp "$work/supplied.ir" "$work/replayed.ir"
awk -F '\t' '{split($3,n,".");total[n[1]]++}END{print total["Vector"],total["Multiset"]}' "$work/replayed.ir"
