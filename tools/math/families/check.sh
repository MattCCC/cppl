#!/usr/bin/env bash
# Run in the isolated renderer work directory. Check selected subsets
# without the upstream dump and reject a mutation of a proof edge.
set -euo pipefail
export LC_ALL=C
here=$(cd "$(dirname "$0")/.." && pwd)
bash "$here/families/pin.sh" "$here/library.ir" --check
mkdir no-environment
export CPPL_MATH_INPUT=$PWD/no-environment
for family in multiset vector; do
    sort "$family-out/checked" > "$family-out/checked.sorted"
    # Keep the exact statements that the family decoder checked, including all guards.
    cut -f2- "$family-out/checked.sorted" > "$family-out/source-laws"
    awk -F '\t' -v prefix="List.${family}_" 'index($1,prefix)==1' translated |
        sort > "$family-out/rendered-laws"
    cmp "$family-out/source-laws" "$family-out/rendered-laws"
    sort -r "$family.ir" > reversed.ir
    bash "$here/family.sh" "$family" reversed.ir "$family-reversed" | cmp - "$family-out/checked.sorted"
    awk -F '\t' 'BEGIN{OFS=FS} NR==1{$7=$7 ",unlisted"} {print}' "$family.ir" > changed.ir
    if bash "$here/family.sh" "$family" changed.ir "$family-mutation" > mutation.out 2> mutation.err; then
        echo "accepted changed $family proof dependency without reference" >&2
        exit 1
    fi
    [[ ! -s mutation.out ]]
done
