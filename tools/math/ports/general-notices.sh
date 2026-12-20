#!/usr/bin/env bash
# Copy attribution comments only. This utility never supplies declarations,
# expressions, dependency names or proof status to the translator.
set -euo pipefail
export LC_ALL=C
[[ $# == 3 ]] || { echo "general-notices.sh RUN MATHLIB LEAN_PREFIX" >&2; exit 2; }
run=$(realpath -e "$1")
lib=$(realpath -e "$2")
lean=$(realpath -e "$3")
[[ $(git -C "$lib" rev-parse HEAD) == f897ebcf72cd16f89ab4577d0c826cd14afaafc7 ]]
[[ $("$lean/bin/lean" --githash) == 797c613eb9b6d4ec95db23e3e00af9ac6657f24b ]]
git -C "$lib" diff --quiet HEAD -- Mathlib lake-manifest.json
(cd "$run" && sha256sum --quiet -c snapshot.sha256)
for pkg in aesop batteries importGraph LeanSearchClient plausible proofwidgets Qq; do
    rev=$(jq -er --arg name "$pkg" '.packages[] | select(.name==$name) | .rev' "$lib/lake-manifest.json")
    [[ $(git -C "$lib/.lake/packages/$pkg" rev-parse HEAD) == "$rev" ]]
    git -C "$lib/.lake/packages/$pkg" diff --quiet HEAD -- '*.lean' LICENSE
done
awk -F '\t' 'NR==FNR{selected[$1]; next} $1 in selected{print $2}' "$run/laws.tsv" "$run/sources.tsv" |
    sort -u | awk -v lib="$lib" -v lean="$lean" '
        BEGIN {
            packages["Aesop"]="aesop"; packages["Batteries"]="batteries"
            packages["ImportGraph"]="importGraph"; packages["ProofWidgets"]="proofwidgets"
            packages["Plausible"]="plausible"; packages["LeanSearchClient"]="LeanSearchClient"
            packages["Qq"]="Qq"
        }
        {
            split($0,name,".")
            if(name[1] in packages) root=lib "/.lake/packages/" packages[name[1]]
            else if(name[1]=="Mathlib") root=lib
            else if(name[1]~/^(Lean|Std|Init)$/)root=lean "/src/lean"
            else exit 2
            path=$0
            gsub(/[.]/,"/",path)
            file=root "/" path ".lean"
            comment=""
            active=0
            for(i=1;i<=128;i++) {
                status=getline line < file
                if(status<0){ print "missing license source " file > "/dev/stderr";exit 2 }
                if(status==0) break
                if(!active && line~/^\/-/) active=1
                if(active) {
                    comment=comment line "\n"
                    if(line~/-\//) {
                        if(tolower(comment)~/copyright|released under|licensed under|spdx-license-identifier/)break
                        comment=""
                        active=0
                    }
                } else if(line~/^--/ && tolower(line)~/copyright|licensed under|spdx-license-identifier/){
                    comment=comment line "\n"
                } else if(line!~/^([[:space:]]*$|--|module$|prelude$)/) break
            }
            close(file)
            if(tolower(comment)!~/copyright|released under|licensed under|spdx-license-identifier/)comment=""
            print "[" $0 "]"
            printf "%s",comment
        }
    '
