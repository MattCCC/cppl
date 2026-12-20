# Aggregate by original declaration, even if discovery tried several typed
# instances. A selected instance covers only its concrete C++L statement.
BEGIN {
    FS=OFS="\t"
    n=split("deferred decode translate alias proof review published",order," ")
    for(i=1;i<=n;i++)rank[order[i]]=i
}
function stop(msg){print msg, FILENAME, FNR > "/dev/stderr"; invalid=1; exit 2}
FILENAME==ARGV[1] {
    if($1!="D1" || NF!=7)stop("invalid routed declaration")
    src=$2=="lean"?"lean":($3~/^mathcomp\./?"mathcomp":"stdlib")
    id=src SUBSEP $3
    if(id in routed)stop("repeated declaration")
    routed[id]=1
    if(src=="lean" && $3~/^((Exposed|Rewritten)(Int|Nat|Bool)|LogicBool|Nested(Int|Nat|Bool|Set)|Generic(Int|Nat|Bool|Set)|IntervalInt)\./){
        if($7=="" || $7=="-" || index($7,","))stop("invalid origin")
        parent[id]=src SUBSEP $7
    }
    next
}
FILENAME==ARGV[2] {
    id=$3 SUBSEP $4
    if(NF!=6 || !($1 in rank) || outcome[id]++)stop("invalid outcome")
    if(($1=="deferred")== (id in routed))stop("partition mismatch")
    if(!(id in parent))original[id]=1
    key=id in parent?parent[id]:id
    if(rank[$1]>score[key] || (rank[$1]==score[key] && key==id)){
        score[key]=rank[$1]
        source[key]=$3
        via[key]=(id==key?"direct":"view")
    }
    next
}
END {
    if(invalid)exit 2
    for(id in routed)if(!(id in outcome))stop("missing outcome")
    for(key in score){
        if(!(key in original))stop("missing original")
        group=source[key] OFS order[score[key]] OFS via[key]
        count[group]++
    }
    if(length(original)!=296619 || length(score)!=length(original))stop("inventory mismatch")
    for(group in count)print group,count[group]
}
