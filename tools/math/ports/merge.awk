# Inputs are the named partition outcomes, native spellings and structural
# drafts. Keys here always name the pinned original, never a specialization.
BEGIN {FS=OFS="\t"}
function fail(s){print s,FILENAME,FNR > "/dev/stderr"; invalid=1; exit 2}
FILENAME==ARGV[1] {
    if(NF!=6 || seen[$3,$4]++)fail("duplicate outcome")
    if($1=="draft"){
        if(($3,$6) in ids)fail("ambiguous draft")
        ids[$3,$6]=$4
    } else if($1!="decode" && $1!="translate")fail("invalid outcome")
    next
}
FILENAME==ARGV[2] {
    if(NF!=3 || !(($1,$2) in ids))fail("unknown adapter draft")
    name=ids[$1,$2]
    delete ids[$1,$2]
    draft[$1,name]=$3
    next
}
{
    if(NF!=3 || direct[$1,$2]++)fail("repeated direct draft")
    print
    delete draft[$1,$2]
}
END {
    if(invalid || length(ids))exit 2
    for(k in draft){
        split(k,key,SUBSEP)
        print key[1],key[2],draft[k]
    }
}
