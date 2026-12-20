#!/usr/bin/env bash
set -euo pipefail
export LC_ALL=C
here=$(cd "$(dirname "$0")" && pwd)
source "$here/../multiset/input.sh"
decode_family Vector c70e54ee8c989c90cc21ff55c03768d1bf77fecb02caa82adca8dd4e5a0ff58e "$@"
