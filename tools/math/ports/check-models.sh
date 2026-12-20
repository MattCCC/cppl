#!/usr/bin/env bash
# Isolated selection and mutations. Never used as candidates or evidence.
set -euo pipefail
export LC_ALL=C
here=$(cd "$(dirname "$0")/.." && pwd)
scratch=$(mktemp -d "${2:?scratch}/models.XXXXXXXX")
for name in Nat.mod_zero Int.tmod_zero Finset.ext; do
    bash "$here/native.sh" take "${1:?port archive}" "$scratch/$name" source=lean name="$name"
done
bash "$here/native.sh" check-models "$scratch"
