#!/usr/bin/env bash
# The compact streams omit names, so bind them back to the exact pinned
# declaration order and check the full keyed exports before using a role.
set -euo pipefail
export LC_ALL=C
here=$(cd "$(dirname "$0")" && pwd)
input=$(realpath -e "${1:?environment directory}")
out=${2:?fresh roles directory}
mkdir "$out"
cd "$out"
for env in lean rocq; do
    file=math-public.ir
    if [[ $env == rocq ]]; then file=math-boot.ir; fi
    cut -f3 "$input/$file" > "$env.names"
    gzip -dc "$here/$env.roles.gz" > "$env.columns"
    paste "$env.names" "$env.columns" > "$env.roles"
done
sha256sum --quiet -c "$here/roles.sha256"
