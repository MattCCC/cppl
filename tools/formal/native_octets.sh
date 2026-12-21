#!/usr/bin/env bash
# A second input to Rocq. Do not escape quotes, split source lines or
# reuse native_coq_list. Each hex word starts with a sentinel 1 so that
# even leading zero bytes have an unambiguous representation.
set -euo pipefail
source "$(dirname "${BASH_SOURCE[0]}")/native_source_lib.sh"
[[ $# == 1 ]] || { echo "usage: $0 ROOT" >&2; exit 2; }
native_inventory "$1"

words() {
    od -A n -v -t x1 | awk '
        NF < 1 || NF > 32 {exit 1}
        {
            printf "%s0x1", (NR == 1 ? "[" : ";\n   ")
            for (i = 1; i <= NF; ++i) {
                if ($i !~ /^[0-9a-f][0-9a-f]$/) exit 1
                printf "%s", $i
            }
        }
        END {if (!NR) exit 1; printf "]"}'
}

printf '%s\n' 'From Stdlib Require Import NArith List.' 'Import ListNotations.' \
    'Local Open Scope N_scope.' 'Definition source_octets : list (list N * list N) := ['
separator=''
while read -r _ path _; do
    printf '%s\n  (' "$separator"
    printf '%s\n' "$path" | words
    printf ',\n   '
    words < "$1/$path"
    printf ')'
    separator=';'
done < "$native_manifest"
printf '\n].\n'
