#!/usr/bin/env bash
# Run a whole decoder pass, then isolate changed successes for human review.
# This stage never publishes a law or edits a tracked file.
set -euo pipefail
export LC_ALL=C
here=$(cd "$(dirname "$0")" && pwd)
root=$(cd "$here/../.." && pwd)
input=$(cd "${1:?pinned input directory}" && pwd)
prior=${2:-}
work=$(mktemp -d "$input/intake.XXXXXXXX")
echo "$work" >&2
fingerprint() {
    (cd "$here" && sha256sum *.awk *.sh *.txt *.ir *.tsv environments.sha256 backlog/*.awk)
    (cd "$here" && sha256sum families/{multiset,vector}/{decode.awk,run.sh} families/multiset/{d1.awk,input.sh})
    (cd "$here" && sha256sum native/{*.cpp,*.hpp,CMakeLists.txt} ../../src/json/{src/json.cpp,include/cppl/json/json.hpp} ../../compiler/source/{src/digest.cpp,include/cppl/source/digest.hpp})
    (cd "$root/build/dev/bin" && sha256sum cppl cppl-recheck)
}
fingerprint > "$work/inputs.sha256"
bash "$here/render.sh" "$here/library.ir" "$work"
dir=$(bash "$root/tests/support/bounded.sh" bash "$here/discover.sh" "$input")
if [[ -n $prior ]]; then
    prior=$(cd "$prior" && pwd)
    replay=$(bash "$here/incremental.sh" "$dir" "$prior")
    sort "$prior/review" > "$work/before"
else
    if [[ ${CPPL_MATH_JOBS:-2} == 1 ]]; then
        bash "$root/tests/support/bounded.sh" bash "$here/reconstruct.sh" "$dir" > "$work/log"
        replay=$(head -1 "$work/log")
    else
        replay=$(bash "$here/parallel.sh" "$dir" "${CPPL_MATH_JOBS:-2}")
    fi
    : > "$work/before"
fi
fingerprint | cmp - "$work/inputs.sha256"
sort "$replay/review" > "$work/after"
sort -cu "$work/after"
comm -13 "$work/before" "$work/after" > "$work/new.tsv"
comm -23 "$work/before" "$work/after" > "$work/removed.tsv"
bash "$here/native.sh" shortlist "$work/original" "$work/new.tsv" "$here/local.txt" --audit \
    > "$work/original.ids" 2> "$work/original.audit"
awk -F '\t' 'FILENAME==ARGV[1]{keep[$1,$2]=1;next} ($1,$2) in keep' \
    "$work/original.ids" "$work/new.tsv" > "$work/distinct.tsv"
probe=$(bash "$here/premises.sh" "$work" "$work/distinct.tsv")
cp "$probe/contradicted" "$work/contradicted.tsv"
awk -F '\t' 'FILENAME==ARGV[1]{skip[$1,$2]=1;next} !(($1,$2) in skip)' \
    "$work/contradicted.tsv" "$work/distinct.tsv" > "$work/filtered.tsv"
bash "$here/native.sh" shortlist "$work/translated" "$work/filtered.tsv" "$here/local.txt" --audit \
    > "$work/shortlist.tsv" 2> "$work/audit"
awk -F '\t' '$1=="same-form"{print > "/dev/stderr";failed=1} END{exit failed+0}' \
    "$work/original.audit" "$work/audit"
awk -F '\t' '
    FILENAME==ARGV[1] { if (NF!=2 || requested[$1,$2]++)exit 2;next }
    ($1,$2) in requested {
        split($2,part,".")
        print $1 "\t" part[1]
        delete requested[$1,$2]
    }
    END{if(length(requested))exit 2}' "$work/shortlist.tsv" "$work/new.tsv" |
    sort | uniq -c | sort -rn > "$work/groups"
fingerprint | cmp - "$work/inputs.sha256"
wc -l "$work/new.tsv" "$work/removed.tsv" "$work/contradicted.tsv" "$work/shortlist.tsv" >&2
sed -n '1,12p' "$work/groups" >&2
echo "$replay" > "$work/replay"
echo "$work"
