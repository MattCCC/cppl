#!/usr/bin/env bash
set -euo pipefail
source "$(dirname "${BASH_SOURCE[0]}")/native_source_lib.sh"
root=${1:-$(cd "$native_tools/../.." && pwd)}
[[ $# -le 1 ]] || { echo "usage: $0 [ROOT]" >&2; exit 2; }
native_inventory "$root"
printf 'M7 PARTIAL: all %s native source identities match; no semantic proof implied.\n' "$(awk 'END {print NR}' "$native_manifest")"
