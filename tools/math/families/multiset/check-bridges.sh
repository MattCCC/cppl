#!/usr/bin/env bash
# Run with bash tests/support/bounded.sh from the repository root.
set -euo pipefail
export LC_ALL=C
root=$(cd "$(dirname "$0")/../../../.." && pwd)
export PATH="$root/tmp/lean-4.24.0-linux/bin:$PATH"
mkdir -p "$root/tmp/families"
out=$(mktemp -d "$root/tmp/families/bridges.XXXXXXXX")
echo "$out"
cd "$root/tmp/lean-mathlib"
[[ $(git rev-parse HEAD) == f897ebcf72cd16f89ab4577d0c826cd14afaafc7 ]]
[[ $(lean --githash) == 797c613eb9b6d4ec95db23e3e00af9ac6657f24b ]]
git diff --quiet HEAD -- Mathlib Mathlib.lean lean-toolchain lake-manifest.json
export LEAN_PATH="$(lake env printenv LEAN_PATH)"
failure=0
for bridge in multiset/{Bridges,Order,Observations,Divisibility,Composition} vector/{Bridges,Higher,Comparison,Effects}; do
    lean -DwarningAsError=true "$root/tools/math/families/$bridge.lean" \
        > "$out/${bridge//\//-}.log" 2>&1 || failure=1
done
exit "$failure"
