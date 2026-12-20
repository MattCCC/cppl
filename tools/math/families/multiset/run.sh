#!/usr/bin/env bash
set -euo pipefail
export LC_ALL=C
here=$(cd "$(dirname "$0")" && pwd)
source "$here/input.sh"
decode_family Multiset cb6923abd82ba435611d4e754621f10001822e5f471b079fa202e5fcdfcd5b2d "$@"
