#!/usr/bin/env bash
# Compare the README to a completed pinned discovery and independent replay.
set -euo pipefail
export LC_ALL=C
root=$(cd "$(dirname "$0")/../.." && pwd)
run=$(cd "${1:?replay directory}" && pwd)
cd "$run"
sort ../matched | cmp - "$root/tools/math/library.ir"
for header in "$root"/stdlib/include/cppl/math/*.hpp; do
    laws=$(grep -c '^law ' "$header")
    grep -Fq "| ${header##*/} | $laws |" "$root/tools/math/README.md"
done
awk -F '\t' '
    $2=="lean" && $4~/^Mathlib\./ {mathlib++; next}
    $2=="lean" && $4~/^Init\./ {lean++; next}
    $2=="lean" && $4~/^Std\./ {std++; next}
    $2=="lean" && $4~/^Batteries\./ {batteries++; next}
    $2=="rocq" && $3~/^Stdlib\./ {stdlib++; next}
    $2=="rocq" && $3~/^mathcomp\./ {mc++; next}
    {exit 1}
    END {print stdlib " Stdlib records, " mc " MathComp records, " lean " Lean Init records, " std " Lean Std records, " batteries " Batteries records and " mathlib " Mathlib module records."}
' "$root/tools/math/library.ir" | grep -Ff - <(tr '\n' ' ' < "$root/tools/math/IMPORT.md") > /dev/null
sort ../candidates | cmp - accounted
{ cat review; cut -f2- rejected; } | sort | cmp - accounted
cat group-*.work/pending | cmp - review
for group in group-*.work; do
    if [[ -s $group/pending ]]; then
        cut -f3 "$group/pending" | cmp - "$group/batch.cpp"
        awk -F"'" '/^PROVEN obligation .*: law proposition / {print $2}' "$group/replay" |
            sort | cmp - "$group/proven"
    fi
done
archive=$root/tools/math/backlog/general
(cd "$archive" && sha256sum --quiet -c archive.sha256)
drafts=$(xz -dc "$archive/catalog.tsv.xz" | awk -F '\t' '
    NF!=14 {exit 2}
    $5=="native-syntax" || $5=="requires-model" {
        if ($13!~/^law math_Lean(Esc)?_/) exit 2
        n++
    }
    END {if(NR!=279034 || !n)exit 2; print n}')
awk -v passed="$(wc -l < review)" -v candidates="$(wc -l < ../candidates)" -v drafts="$drafts" \
    -v laws="$(grep -h '^law ' "$root"/stdlib/include/cppl/math/*.hpp | wc -l)" '
    function grouped(n,    s) {
        while (n>=1000) {
            s=sprintf(",%03d",n%1000) s
            n=int(n/1000)
        }
        return n s
    }
    function badge(n,    s) {
        s=grouped(n)
        gsub(/,/,"%2C",s)
        return s
    }
    NR==FNR {counts[$1]=$2; next}
    /^## Corpus and verification results$/ {active=1; next}
    /^## / {active=0}
    FILENAME==ARGV[3] && index($0,"**" grouped(laws) " reusable laws**") {library=1}
    FILENAME==ARGV[3] && index($0,grouped(counts["declarations"]) " upstream declarations") {corpus=1}
    FILENAME==ARGV[3] && index($0,"**" grouped(drafts) " draft translations**") {queue=1}
    FILENAME==ARGV[3] && index($0,"Math_Index-" badge(counts["declarations"]) "-") {indexBadge=1}
    FILENAME==ARGV[3] && index($0,"Verified_Laws-" badge(laws) "-") {lawBadge=1}
    active && /^\| / {rows[$2]=$3}
    END {
        if (!library || !corpus || !queue || !indexBadge || !lawBadge || length(counts)!=4 ||
            rows["Upstream declarations indexed"]!=grouped(counts["declarations"]) ||
            rows["Theorem records from Mathlib modules within that index"]!=grouped(counts["mathlib"]) ||
            rows["Direct references in declaration types"]!=grouped(counts["type_references"]) ||
            rows["Direct references in proof and definition bodies"]!=grouped(counts["body_references"]) ||
            rows["Candidate translations that passed independent kernel replay"]!=(grouped(passed) " of " grouped(candidates))) {
            print "README math statistics differ from the selected run" > "/dev/stderr"
            exit 1
        }
    }' ../counts FS=' *[|] *' "$root/README.md" "$root/tools/math/IMPORT.md"
echo "README math statistics match the selected run."
