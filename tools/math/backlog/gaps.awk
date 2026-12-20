# Rank type dependencies absent from successfully decoded declarations in
# the same partition. This is a prioritization heuristic, never evidence.
BEGIN {
    FS=OFS="\t"
    if(symbol!="")width=split(symbol,requested,",")
    if(width=="")width=1
    if(width!~/^[1-4]$/)exit 2
}
NR==FNR {
    if(NF!=6)exit 2
    src=$3=="lean"?"lean":"rocq"
    key=src SUBSEP $4
    row[key]=$0
    family[key]=$5
    if($1=="decode")failed[key]=1
    next
}
{
    key=$2 SUBSEP $3
    if(NF!=7 || $1!="D1" || !(key in row) || seen[key]++)exit 2
    f=family[key]
    if((partition!="" && f!=partition) || $6=="-")next
    if(key in failed)deps[key]=$6
    else {
        n=split($6,refs,",")
        for(i=1;i<=n;i++)known[f,refs[i]]=1
    }
}
END {
    for(key in row)if(!(key in seen))exit 2
    for(key in deps){
        f=family[key]
        n=split(deps[key],refs,",")
        missing=0
        for(i=1;i<=n;i++)if(!((f,refs[i]) in known)){
            if(++missing>width)break
            last=missing==1?refs[i]:last "," refs[i]
        }
        if(missing!=width)continue
        if(symbol!=""){
            if(last==symbol)print row[key]
        }else counts[f,last]++
    }
    for(k in counts){
        split(k,p,SUBSEP)
        print counts[k],p[1],p[2]
    }
}
