#!/usr/bin/env bash
# Offline manifests cover exactly the selected records, including dependency
# lists. Emit new pins only after a byte-for-byte join against the full dump.
set -euo pipefail
export LC_ALL=C
here=$(cd "$(dirname "$0")/.." && pwd)
library=$(realpath "${1:?selected library.ir}")
[[ -e $library ]]
mode=${2:?pinned D1 directory or --check}
work=$(mktemp -d "$PWD/pins.XXXXXXXX")
families=(multiset vector)
family_sums() {
    local kind
    for kind in "${families[@]}"; do
        awk -F '\t' -v ns="${kind^}." '
            index($3,ns)==1 {
                if (NF!=7 || $1!="D1" || $2!="lean" || seen[$3]++) exit 2
                print
            }' "$library" | sort > "$work/$kind"
        if [[ -s $work/$kind ]]; then
            printf '%s\t%s\n' "$kind" "$(sha256sum < "$work/$kind" | cut -d' ' -f1)"
        fi
    done
}
family_sums > "$work/pins"
if [[ $mode == --check ]]; then
    cmp "$work/pins" "$here/family-pins.tsv"
    exit
fi
input=$(cd "$mode" && pwd)
(cd "$input" && grep -F '  math-public.ir' "$here/environments.sha256" | sha256sum --quiet -c -)
cat "$work/multiset" "$work/vector" > "$work/selected"
awk -F '\t' '
    FILENAME==ARGV[1] {selected[$3]=$0;next}
    $3 in selected {
        if (seen[$3]++ || selected[$3]!=$0) exit 2
    }
    END{if(length(selected)!=length(seen))exit 2}' "$work/selected" "$input/math-public.ir"
cat "$work/pins"
