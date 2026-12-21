#!/usr/bin/env bash
# Materialize the declarations only for exact CommMonoid and AddCommMonoid dependencies.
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
function checkInstance(text,alias,level,   head,where,rest,key,end,found,carrier,position) {
    head="@Instance<" alias "<"
    rest=text
    while ((where=index(rest,head))) {
        rest=substr(rest,where+length(head))
        if(index(rest,level ", ")!=1)exit 2
        rest=substr(rest,length(level)+3)
        end=index(rest,">> ")
        if(!end)exit 2
        key=substr(rest,1,end-1)
        if(key~/^x(0|[1-9][0-9]*)$/) {
            carrier=index(text,"@Type<" level "> " key ", ")
            if(!carrier || carrier>=length(text)-length(rest))exit 2
            if(level~/^u/) {
                position=index(text,"@Level " level ", ")
                if(!position || position>=carrier)exit 2
            }
        } else if(level!="0" || key!~/^(@N|@Z|bool)$/)exit 2
        found=1
    }
    return found
}
FILENAME==ARGV[1] {template["CommMonoid"]=template["CommMonoid"] $0 "\n";next}
FILENAME==ARGV[2] {template["AddCommMonoid"]=template["AddCommMonoid"] $0 "\n";next}
FILENAME==ARGV[3] {
    if($7~/(^|,)(add-)?comm-monoid(,|$)/) {
        if(NF!=7 || $2!="requires-model" || $3!~/^[1-9][0-9]*$/ || $1 in used)exit 2
        used[$1]=$3
        if($7~/(^|,)comm-monoid(,|$)/)wanted[$1,"CommMonoid"]=1
        if($7~/(^|,)add-comm-monoid(,|$)/)wanted[$1,"AddCommMonoid"]=1
    }
    next
}
FILENAME==ARGV[4] {
    if(!($1 in used))next
    if(NF!=4 || $1 in levels)exit 2
    levels[$1]=$2
    next
}
FILENAME==ARGV[5] {
    if(!($1 in used))next
    cls=substr($3,3);sub(/@\[.*$/,"",cls)
    if(!(($1,cls) in wanted)) {other[$1]=1;next}
    if(NF!=4 || !($1 in levels) || $3!~/^c:(Add)?CommMonoid@\[[a-zA-Z0-9_]+\]$/ ||
       $4!="class" || seen[$1,$2]++)exit 2
    level=$3;sub(/^.*@\[/,"",level);sub(/\]$/,"",level)
    if(level~/^[0-9]+$/)suffix=level
    else {
        suffix=""
        n=split(levels[$1],params,",")
        for(j=1;j<=n;j++)if(params[j]==level){
            if(suffix!="")exit 2
            suffix="u" (j-1)
        }
        if(suffix=="")exit 2
    }
    if($2!=("Lean" cls "_L" suffix))exit 2
    required[$1,$2]=suffix
    decl=template[cls]
    if(sub("@structure Lean" cls "[(]","@structure " $2 "(",decl)!=1)exit 2
    matched[$1,cls]=matched[$1,cls] $2 ","
    prefix[$1]=prefix[$1] decl
    print $1,$2,$3 > "instances.tsv"
    next
}
$1 in used {
    if(NF!=2 || !($1 in prefix) || $2!~/^law math_Lean(Esc)?_[[:alnum:]_]+\(/ ||
       $2!~/\);$/ || $2~/;.|[[:cntrl:]#]/)exit 2
    kinds=0
    for(cls in template)if(($1,cls) in wanted){
        if(!(($1,cls) in matched))exit 2
        n=split(matched[$1,cls],aliases,",")
        for(j=1;j<n;j++)if(!checkInstance($2,aliases[j],required[$1,aliases[j]]))other[$1]=1
        kinds++
    }
    if(!other[$1]) {
        if(used[$1]!=kinds)exit 2
        file=sprintf("unit-%06d.cpp",++count)
        printf "%s%s\n",prefix[$1],$2 > file
        if(close(file)!=0)exit 2
        print $1,file > "ready.tsv"
    }
    delete used[$1]
}
END{if(length(used))exit 2}
' "$here/CommMonoid.cppl" "$here/AddCommMonoid.cppl" "$src/index.tsv" "$src/binders.tsv" "$src/references.tsv" "$src/laws.tsv"
wc -l instances.tsv ready.tsv
