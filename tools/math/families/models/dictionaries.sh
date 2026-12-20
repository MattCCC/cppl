#!/usr/bin/env bash
# Materialize the declaration only for exact CommMonoid dependencies.
# Keep the entire Law byte-for-byte, including its universe arguments.
set -euo pipefail
export LC_ALL=C
here=$(cd "$(dirname "$0")" && pwd)
src=$(realpath -e "${1:?general scan directory}")
out=${2:?fresh output directory}
(cd "$src" && sha256sum --quiet -c snapshot.sha256)
mkdir -m 700 "$out"
out=$(realpath -e "$out")
cd "$out"
touch instances.tsv ready.tsv
awk -F '\t' '
BEGIN {OFS=FS}
FILENAME==ARGV[1] {template=template $0 "\n";next}
FILENAME==ARGV[2] {
    if($7~/(^|,)comm-monoid(,|$)/) {
        if(NF!=7 || $2!="requires-model" || $3!~/^[1-9][0-9]*$/ || $1 in used)exit 2
        used[$1]=$3
    }
    next
}
FILENAME==ARGV[3] {
    if(!($1 in used))next
    if($3!~/^c:CommMonoid@\[/) {other[$1]=1;next}
    if(NF!=4 || $2!~/^LeanCommMonoid_L(u)?[0-9]+$/ || $4!="class" || seen[$1,$2]++)exit 2
    decl=template
    if(sub(/@structure LeanCommMonoid\(/,"@structure " $2 "(",decl)!=1)exit 2
    prefix[$1]=prefix[$1] decl
    print $1,$2,$3 > "instances.tsv"
    next
}
$1 in used {
    if(NF!=2 || !($1 in prefix) || $2!~/^law math_Lean(Esc)?_[[:alnum:]_]+\(/ ||
       $2!~/\);$/ || $2~/;.|[[:cntrl:]#]/ || !index($2,"@Instance<LeanCommMonoid_L"))exit 2
    if(!other[$1]) {
        if(used[$1]!=1)exit 2
        file=sprintf("unit-%06d.cpp",++count)
        printf "%s%s\n",prefix[$1],$2 > file
        if(close(file)!=0)exit 2
        print $1,file > "ready.tsv"
    }
    delete used[$1]
}
END{if(length(used))exit 2}
' "$here/CommMonoid.cppl" "$src/index.tsv" "$src/references.tsv" "$src/laws.tsv"
wc -l instances.tsv ready.tsv
