#!/usr/bin/env bash
# SPEC SCHEMA-023, SCHEMA-024, SCHEMA-052. Replay actual scan rows, then
# change one edge at a time in a separate, checksummed test directory.
set -euo pipefail
export LC_ALL=C
here=$(cd "$(dirname "$0")" && pwd)
scan=$(realpath -e "${1:?general scan directory}")
mkdir "${2:?fresh scratch directory}"
cd "$2"
bash "$here/dictionaries.sh" "$scan" full
mkdir sample
for part in index binders references laws; do
    awk -F '\t' '$1=="mul_pow" || $1=="nsmul_add"' "$scan/$part.tsv" > "sample/$part.tsv"
    [[ $(wc -l < "sample/$part.tsv") == 2 ]]
done
(cd sample && sha256sum ./*.tsv > snapshot.sha256)
bash "$here/dictionaries.sh" sample units
[[ $(wc -l < units/ready.tsv) == 2 ]]
while IFS=$'\t' read -r name file; do
    awk -F '\t' -v id="$name" '$1==id{print $2}' sample/laws.tsv | cmp - <(tail -1 "units/$file")
    case $name in
        mul_pow) grep -Fxq '    @Fn<@N,T,T> npow;' "units/$file" ;;
        nsmul_add) grep -Fxq '    @Fn<@N,T,T> nsmul;' "units/$file" ;;
        *) exit 2 ;;
    esac
done < units/ready.tsv
for mutation in class alias level category; do
    mkdir "$mutation"
    cp sample/{index,binders,laws}.tsv "$mutation/"
    awk -F '\t' -v mode="$mutation" 'BEGIN{OFS=FS}
        $1=="nsmul_add" {
            if(mode=="class")sub(/AddCommMonoid/,"CommMonoid",$3)
            if(mode=="alias")sub(/_Lu0$/,"_Lu1",$2)
            if(mode=="level")sub(/@\[[^]]+\]$/,"@[v]",$3)
            if(mode=="category")$4="definition"
        }
        {print}' sample/references.tsv > "$mutation/references.tsv"
    if cmp -s sample/references.tsv "$mutation/references.tsv"; then exit 2; fi
    (cd "$mutation" && sha256sum ./*.tsv > snapshot.sha256)
    if bash "$here/dictionaries.sh" "$mutation" "$mutation/out"; then exit 2; fi
done
