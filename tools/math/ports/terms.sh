#!/usr/bin/env bash
# Verify both independent inputs before joining them. Never accept a body
# solely because it mentions the same dependencies as another proof.
set -euo pipefail
export LC_ALL=C
here=$(cd "$(dirname "$0")" && pwd)
input=$(realpath -e "${1:?D1 directory}")
archive=$(realpath -e "${2:?T1 directory}")
(cd "$input" && head -3 "$here/../environments.sha256" | sha256sum --quiet -c -)
cd "$archive"
for assistant in lean rocq; do
    hash=$(gzip -dc "$assistant.t1.gz" | sha256sum | cut -d' ' -f1)
    grep -Fxq "$hash  $assistant.t1" "$here/terms.sha256" || { echo "wrong $assistant T1" >&2; exit 1; }
done
out=$(mktemp -d "$archive/audit.XXXXXXXX")
node --max-old-space-size=6144 "$here/terms.mjs" "$input" "$archive" "$out/terms.tsv"
(cd "$out" && tail -1 "$here/terms.sha256" | sha256sum --quiet -c -)
echo "$out/terms.tsv"
