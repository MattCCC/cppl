#!/usr/bin/env bash
# Run only in a fresh discovery directory with the D1 partitions present.
set -euo pipefail
export LC_ALL=C
here=$(cd "$(dirname "$0")" && pwd)
[[ ! -e proposals && ! -e candidates && ! -e drafts ]] || exit 2
mode=${1:-release}
[[ $mode == release || $mode == --draft ]] || exit 2
presentation() {
    if [[ $mode == --draft ]]; then cat
    else awk -v manifest="$here/proof-forms.txt" -f "$here/proof-form.awk"
    fi
}
scalar_terms() {
    if [[ $mode == --draft ]]; then
        awk -v rejected="$source.refused" -f "$here/translate.awk" "$source.trees"
    else
        awk -v manifest="$here/direct-truncation.txt" -f "$here/truncation.awk" "$source.trees" |
            awk -v exact="$here/exact-subtraction.txt" -v rejected="$source.refused" -f "$here/translate.awk"
    fi
}
touch stdlib.later mathcomp.later lean.later boolean.later lattice.later finset.later list.later
for source in stdlib mathcomp lean; do
    awk -v rejected="$source.unsupported" -v postpone="$source.later" -v routeStdlib=1 -f "$here/direct.awk" -f "$here/decode.awk" "$source.ir" > "$source.trees"
    scalar_terms |
        presentation |
        awk -v source="$source" '{print source "\t" $0}' >> proposals
done
for source in finset bitvec list fin set maps; do
    decoder=$source
    if [[ $source == set ]]; then decoder=finset; fi
    extra=()
    if [[ $source == finset ]]; then extra=(-v postpone=finset.later); fi
    if [[ $source == bitvec ]]; then extra+=(-f "$here/word.awk"); fi
    if [[ $source == list ]]; then extra=(-v postpone=list.later -f "$here/rocq-list.awk"); fi
    awk -v rejected="$source.unsupported" -v routeCollections=1 -f "$here/direct.awk" "${extra[@]}" -f "$here/$decoder.awk" "$source.ir" |
        presentation |
        awk '{print ($1~/^List\.rocq_std_/?"stdlib":($1~/^List\.rocq_mc_/?"mathcomp":"lean")) "\t" $0}' >> proposals
done
awk -v rejected=binary.unsupported -f "$here/decode.awk" binary.ir > binary.trees
awk -v rejected=binary.refused -f "$here/translate.awk" binary.trees |
    awk '{print "stdlib\t" $0}' >> proposals
awk -v rejected=interval.unsupported -v postpone=interval.later -f "$here/direct.awk" -f "$here/interval.awk" interval.ir |
    awk '{print "lean\t" $0}' >> proposals
awk -v rejected=boolean.unsupported -v postpone=boolean.later -f "$here/decode.awk" boolean.ir > boolean.trees
awk -v rejected=boolean.refused -f "$here/translate.awk" boolean.trees |
    presentation |
    awk '{print "lean\t" $0}' >> proposals
awk -v rejected=lattice.unsupported -v postpone=lattice.later -v routeSet=1 -f "$here/direct.awk" -f "$here/finset.awk" lattice.ir |
    presentation |
    awk '{print "lean\t" $0}' >> proposals
for source in dictionary multiset vector; do
    bash "$here/family.sh" "$source" "$source.ir" "$source-out" >> proposals
    cp "$source-out/unsupported" "$source.unsupported"
done
if [[ $mode == --draft ]]; then
    # Preserve every first rendering, including duplicates and failed proofs.
    mv proposals drafts
    exit 0
fi
touch interval.later
cat boolean.later lattice.later finset.later interval.later >> lean.later
# Prefer established names when a new translation restates a law.
awk -F '\t' 'FILENAME==ARGV[4] {lateArray[$1]=1;next}
    FILENAME!=ARGV[5] {split(FILENAME,source,".");postpone[source[1],$1]=1;next}
    $1=="lean" && ($2 in lateArray) {extra[++y]=$0;next}
    $1=="lean" && $2~/^List\.(multiset|vector)_/ {extra[++y]=$0;next}
    ($1,$2) in postpone {delayed[++v]=$0;next}
    $2~/^List\.array_/ {arrays[++w]=$0;next}
    $2~/^List\.(rocq|natural)_/ {native[++u]=$0;next}
    $1=="lean" && $2~/^GenericBool\.logic_/ {logic[++l]=$0;next}
    $1=="lean" && $2~/^Generic(Int|Nat|Bool)\.unfold_/ {exposed[++e]=$0;next}
    $1=="lean" && $2~/^Generic(Int|Nat|Bool)\.rewrite_/ {rewritten[++r]=$0;next}
    $1=="lean" && $2~/\.qualified_/ {qualified[++q]=$0;next}
    $1=="lean" && $2~/^Generic(Int|Nat|Bool|Set)\.ext_/ {nested[++m]=$0;next}
    $1=="stdlib" && $2~/\.ext_Stdlib_d/ {later[++n]=$0;next}
    {print} END {for(i=1;i<=n;i++)print later[i];for(i=1;i<=m;i++)print nested[i]
        for(i=1;i<=q;i++)print qualified[i];for(i=1;i<=l;i++)print logic[i]
        for(i=1;i<=e;i++)print exposed[i];for(i=1;i<=r;i++)print rewritten[i];for(i=1;i<=u;i++)print native[i]
        for(i=1;i<=v;i++)print delayed[i];for(i=1;i<=w;i++)print arrays[i]
        for(i=1;i<=y;i++)print extra[i]}' stdlib.later lean.later mathcomp.later list.later proposals |
    awk -v queue=original.aliases -f "$here/header.awk" |
    awk -v tagged=1 -v manifest="$here/guard-forms.txt" -v implications="$here/implication-forms.txt" \
        -v alternatives="$here/alternative-forms.tsv" -f "$here/guard-form.awk" |
    awk -v queue=guarded.aliases -f "$here/header.awk" > candidates
touch original.aliases guarded.aliases
cat original.aliases guarded.aliases > aliases
