#!/usr/bin/env bash
# Materialize restricted C++L text in a fresh directory. No proof status.
set -euo pipefail
export LC_ALL=C
here=$(cd "$(dirname "$0")" && pwd)
library=$(realpath "${1:?library.ir}")
[[ -e $library ]]
run=$(cd "${2:?fresh scratch directory}" && pwd)
cd "$run"
mkdir "$run/math"
fail() { echo "$*" >&2; exit 1; }
sort -cu "$library"
awk -f "$here/dependencies.awk" "$library" > dependency-order
# The offline renderer needs no importer toolchain. Pin the exact D1
# selection together with its roles and text. check-release.sh regenerates
# these from the formal environments. Every target still requires replay.
# Keep the original typed declarations separate from the scalar views.
# Only the former go to the compiler. Pin both to the same D1 records.
awk -F '\t' '
    FILENAME==ARGV[1] {
        if(NF!=3 || !length($1) || $1 in typed || $2!~/^law math_Lean(Esc)?_[a-zA-Z0-9_]+\(/ ||
           $3!~/^law math_Lean(Esc)?_[a-zA-Z0-9_]+\(/)exit 1
        split($2,a,"[(]")
        split($3,b,"[(]")
        if(a[1]!=b[1])exit 1
        typed[$1]=$2
        comparison[$1]=$3
        next
    }
    FILENAME==ARGV[2] {
        if (NF!=3 || $1!~/^(Stdlib|mathcomp)\./ || $2!~/^[vh]+$/ ||
            $3!~/^law math_Rocq_[a-zA-Z0-9_]+\(/ || $1 in selected) exit 1
        selected[$1]=$3
        next
    }
    $2=="lean" && ($3 in typed) {
        print > "typed.ir"
        print $3 "\t" typed[$3] > "typed.laws"
        print $3 "\t" comparison[$3] > "typed.review"
        delete typed[$3]
        next
    }
    $2=="rocq" && ($3 in selected) {
        print > "schema.ir"
        print $3 "\t" selected[$3] > "schema.laws"
        delete selected[$3]
        next
    }
    $3~/^(Finset|Set|GenericSet|NestedSet)\./ {print > "finset.ir"; next}
    $3~/^Fin\./ {print > "fin.ir"; next}
    $3~/^(Array|List|NestedNat\.(Array|List)|Stdlib\.Lists\.List|mathcomp\.boot\.seq)\./ {print > "list.ir"; next}
    $3~/^IntervalInt\./ {print > "interval.ir"; next}
    $3~/^Nested(Nat\.Set|(Nat|Int)\.Finset)\./ && $5~/c:(Set|Finset)\.u?I[coi][coi]@/ {print > "interval.ir"; next}
    $3~/^(BitVec|U?Int(8|16|32|64))\./ {print > "bitvec.ir"; next}
    $3~/^(Option|Function)\./ && $5~/^[phs]:[^ ]+ u:[^ ]+ / {print > "maps.ir"; next}
    $3~/^Std\.(Ext)?(Tree|Hash)(Map|Set)\./ {print > "dictionary.ir"; next}
    $3~/^Multiset\./ {print > "multiset.ir"; next}
    $3~/^Vector\./ {print > "vector.ir"; next}
    {print}
    END {
        if(length(typed)) {print "missing typed input" > "/dev/stderr"; exit 1}
        for (id in selected) {print "missing schema input " id > "/dev/stderr"; exit 1}
    }
' "$here/ports/typed-release.tsv" "$here/ports/release.tsv" "$library" > arithmetic.ir
cat typed.ir "$here/ports/typed-release.tsv" | sha256sum | cmp - "$here/ports/typed-release.sha256"
cat schema.ir "$here/ports/release.tsv" | sha256sum | cmp - "$here/ports/release.sha256"
awk -v rejected="$run/domain.err" -v routeStdlib=1 -f "$here/direct.awk" -f "$here/decode.awk" arithmetic.ir > trees
awk -v manifest="$here/direct-truncation.txt" -f "$here/truncation.awk" trees |
    awk -v exact="$here/exact-subtraction.txt" -v rejected="$run/translation.err" -f "$here/translate.awk" > original
touch maps.ir
for source in dictionary multiset vector; do
    if [[ -s $source.ir ]]; then
        bash "$here/family.sh" "$source" "$source.ir" "$source-out" | cut -f2- >> original
        cp "$source-out/unsupported" "$source.err"
    fi
done
for source in finset bitvec list fin interval maps; do
    extra=(-v routeCollections=1 -v routeSet=1 -f "$here/direct.awk")
    if [[ $source == bitvec ]]; then extra+=(-f "$here/word.awk"); fi
    if [[ $source == list ]]; then extra+=(-f "$here/rocq-list.awk"); fi
    awk -v rejected="$run/$source.err" "${extra[@]}" -f "$here/$source.awk" "$source.ir" >> original
done
cat schema.laws >> original
awk -v manifest="$here/proof-forms.txt" -f "$here/proof-form.awk" original > unguarded
awk -v manifest="$here/guard-forms.txt" -v implications="$here/implication-forms.txt" \
    -v alternatives="$here/alternative-forms.tsv" -f "$here/guard-form.awk" unguarded > translated
awk -F '\t' '$2~/^law math_Rocq_/' translated | cmp - schema.laws
for err in "$run"/*.err; do
    if [[ -s $err ]]; then cat "$err" >&2; fail "untranslated input"; fi
done
cat translated typed.laws | cut -f2 > "$run/laws"
[[ $(wc -l < "$run/laws") -eq $(wc -l < "$library") ]]
# The two views feed comparison tools only. Preserve the typed source
# even where implication or finite indices have a scalar presentation.
cat typed.review >> original
cat typed.review >> translated
cat "$here/local.txt" >> "$run/laws"
sort -cu "$here/sealed-headers.tsv"
sort "$run/laws" | awk -v dir="$run/math" -v sealed="$here/sealed-headers.tsv" -f "$here/header.awk"
awk -F'[ (]' '{print $2}' "$run/laws" | sort > "$run/names"
sort -cu names
