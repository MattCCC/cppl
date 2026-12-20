#!/usr/bin/env bash
# Single discovery slice. Use a fresh directory from scan.mjs. Duplicates
# are compared with the entire earlier queue before scheduling any proof.
set -euo pipefail
export LC_ALL=C
here=$(cd "$(dirname "$0")" && pwd)
root=$(cd "$here/../../.." && pwd)
prior=/dev/null
if [[ -n ${3:-} ]]; then prior=$(realpath -e "$3/all-candidates"); fi
cd "${1:?directory from scan.mjs}"
test ! -e candidates
test -s counts.tsv
run=${2:-$(cat originals)}
src=$root/compiler/driver/src
"${CXX:-c++}" -std=c++20 -Wall -Wextra -Werror -O2 "$here/lower.cpp" \
    "$src"/math_{parser,elaboration,expressions,inductive,dependent,quotient}.cpp -o lower
./lower elaboration.tsv < units.tsv > lowered.tsv
touch aliases.tsv
awk -v queue=aliases.tsv -f "$here/../header.awk" "$run/ready.tsv" lowered.tsv > joined
head -n "$(wc -l < "$run/ready.tsv")" joined | cmp - "$run/ready.tsv"
tail -n "+$((1+$(wc -l < "$run/ready.tsv")))" joined > all-candidates
touch unchanged.tsv
awk -F '\t' '
    FILENAME==ARGV[1] {previous[$1,$2]=$0;next}
    ($1,$2) in previous {
        if(previous[$1,$2]!=$0)exit 2
        print > "unchanged.tsv"
        delete previous[$1,$2]
        next
    }
    {print}
    END{if(length(previous))exit 2}
' "$prior" all-candidates > candidates
{ cut -f1,2 aliases.tsv elaboration.tsv candidates unchanged.tsv | sort; } > accounted
cut -f1,2 units.tsv | sort | cmp - accounted
wc -l units.tsv elaboration.tsv aliases.tsv unchanged.tsv candidates
