#!/usr/bin/env bash
# Materialize restricted C++L text in a fresh directory. No proof status.
set -euo pipefail
export LC_ALL=C
here=$(cd "$(dirname "$0")" && pwd)
library=$(realpath -e "${1:?library.ir}")
run=$(cd "${2:?fresh scratch directory}" && pwd)
cd "$run"
mkdir "$run/math"
fail() { echo "$*" >&2; exit 1; }
sort -cu "$library"
awk -f "$here/dependencies.awk" "$library" > dependency-order
awk -F '\t' '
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
    {print}' "$library" > arithmetic.ir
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
awk -v manifest="$here/proof-forms.txt" -f "$here/proof-form.awk" original > unguarded
awk -v manifest="$here/guard-forms.txt" -v implications="$here/implication-forms.txt" \
    -v alternatives="$here/alternative-forms.tsv" -f "$here/guard-form.awk" unguarded > translated
for err in "$run"/*.err; do
    if [[ -s $err ]]; then cat "$err" >&2; fail "untranslated input"; fi
done
[[ $(wc -l < translated) -eq $(wc -l < "$library") ]]
cut -f2 translated > "$run/laws"
cat "$here/local.txt" >> "$run/laws"
sort -cu "$here/sealed-headers.tsv"
sort "$run/laws" | awk -v dir="$run/math" -v sealed="$here/sealed-headers.tsv" -f "$here/header.awk"
awk -F'[ (]' '{print $2}' "$run/laws" | sort > "$run/names"
sort -cu names
