# Join every deferred declaration to its actual elaborated type dependencies.
# Known means observed in some decoded type in the same assistant, never
# semantic support. Keep exact D1 byte ranges for inexpensive follow-up.
BEGIN { FS=OFS="\t" }
function stop(msg){print FILENAME,FNR,msg > "/dev/stderr"; broken=1; exit 2}
FILENAME==ARGV[1] {
    if(NF!=6)stop("bad queue")
    src=$3=="lean"?"lean":"rocq"
    if((src,$4) in stage)stop("duplicate identity")
    stage[src,$4]=$1
    if($1=="deferred")deferred++
    next
}
FILENAME==ARGV[2] {
    if(NF!=7 || $1!="D1" || !(($2,$3) in stage) || stage[$2,$3]=="deferred" ||
       seen[$2,$3]++)stop("invalid snapshot")
    if(stage[$2,$3]=="decode" || $6=="-")next
    n=split($6,d,",")
    for(i=1;i<=n;i++)known[$2,d[i]]=1
    next
}
{
    if(FNR==1)offset=0
    start=offset
    offset+=length($0)+1
    if(NF!=7 || $1!="D1" || $2!=(FILENAME==ARGV[5]?"lean":"rocq"))stop("bad D1")
    if(FILENAME==ARGV[4] && index($3,"mathcomp.")!=1)next
    if(!(($2,$3) in stage) || original[$2,$3]++)stop("unexpected original")
    if(stage[$2,$3]!="deferred"){
        # Retain the original survey cohort as production support grows.
        if($3~/^mathcomp\.boot\.seq\.[A-Za-z0-9_]+$/ &&
           $5~/^[phs]:[^ ]+ i:Corelib\.(Init\.Datatypes\.(nat|bool)|Numbers\.BinNums\.Z):0 /){
            print $0 > "scalar.ir"
            next
        }
        if(directID~/^List\.(multiset|vector)_/)next
        if(directID!="" && directID!~/^(BN|Pos)\.ext_/ && (directID!~/(\.qualified_|^List\.array_|^Option\.std_)/ ||
           $5~/^[phs]:[^ ]+ c:(Nat|Bool|Int) /))print $0 > "scalar.ir"
        next
    }
    count++
    src=$2=="lean"?"lean":(FILENAME==ARGV[4]?"mathcomp":"stdlib")
    head="other"
    if($5~/^[phs]:/){
        split(substr($5,1,160),parts," ")
        if(src=="lean" && parts[2]~/^c:(Nat|Bool|Int)$/)head=substr(parts[2],3)
        if(src!="lean"){
            if(parts[2]=="i:Corelib.Init.Datatypes.nat:0")head="Nat"
            if(parts[2]=="i:Corelib.Init.Datatypes.bool:0")head="Bool"
            if(parts[2]=="i:Corelib.Numbers.BinNums.Z:0")head="Int"
        }
    }
    missing=0
    gap="-"
    n=$6=="-"?0:split($6,d,",")
    for(i=1;i<=n;i++)if(!(($2,d[i]) in known)){
        missing++
        if(missing==1)gap=d[i]
        else if(missing==2)gap=gap "," d[i]
        else {gap="*";break}
    }
    print src,head,missing,gap,$3,start,length($0)+1 > "frontier.tsv"
    if(head!="other")print $0 > "scalar.ir"
}
END {
    if(broken)exit 2
    if(!count || count!=deferred)stop("missing deferred records")
    for(key in stage){
        if(stage[key]!="deferred" && !(key in seen))stop("missing snapshot row")
        split(key,a,SUBSEP)
        if(a[2]!~/^((Exposed|Rewritten)(Int|Nat|Bool)|LogicBool|NestedInt|NestedNat|NestedSet|NestedBool|GenericInt|GenericNat|GenericBool|GenericSet|IntervalInt)\./ &&
           !(key in original))stop("missing original")
    }
}
