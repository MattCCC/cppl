# Join the discovery partitions by original environment key. A record must
# occupy exactly one partition, even if its name was shortened for emission.
# In a candidate-only pass there is no library file to initialize this array.
BEGIN { FS=OFS="\t"; delete published }
function stop(msg){print msg, FILENAME, FNR > "/dev/stderr"; invalid=1; exit 2}
function id(source,name,   key){
    key=source SUBSEP name
    if(!(key in full))stop("unknown declaration")
    return full[key]
}
function mark(source,name,stage,reason,target,   key){
    key=source SUBSEP name
    if(!(key in file) || taken[key]++)stop("unmatched or repeated outcome")
    if(key in published) {
        if(stage!="review" && stage!="alias")stop("published rejection")
        stage="published"
    }
    print stage,reason,source,name,file[key],(target?target:"-")
}
{
    path=FILENAME;sub(/^.*\//,"",path)
    family=path;sub(/\..*$/,"",family)
}
path=="library.ir" {
    src=$2=="lean"?"lean":($3~/^mathcomp\./?"mathcomp":"stdlib")
    published[src,$3]=1
    next
}
path~/\.ir$/ {
    src=$2=="lean"?"lean":($3~/^mathcomp\./?"mathcomp":"stdlib")
    if(NF!=7 || $1!="D1" || (src,$3) in file)stop("bad record")
    file[src,$3]=family
    shortname=$3
    if(src=="lean")sub(/^Int\./,"Z.",shortname)
    if(src=="mathcomp")sub(/^mathcomp\.boot\.ssrnat\./,"MC.",shortname)
    if(src=="stdlib"){
        sub(/^Stdlib\.NArith\.BinNat\.N\./,"BN.",shortname)
        sub(/^Stdlib\.PArith\.BinPos\.Pos\./,"Pos.",shortname)
        sub(/^Stdlib\.omega\.OmegaLemmas\./,"Omega.",shortname)
        sub(/^Stdlib\.Arith\.PeanoNat\.Nat\./,"Nat.",shortname)
        sub(/^Stdlib\.ZArith\.BinInt\.Z\./,"Z.",shortname)
        sub(/^Stdlib\.ZArith\.Znat\./,"",shortname)
        sub(/^Stdlib\.Bool\.Bool\./,"Bool.",shortname)
    }
    if(directID!="")shortname=directID
    if(family=="list" && src!="lean")shortname=rocqList($3)
    if ((src,shortname) in full)stop("ambiguous short name")
    full[src,shortname]=$3
    next
}
path~/\.(unsupported|refused)$/ {
    n=split($0,a," ")
    src=family=="mathcomp" || family=="stdlib"?family:"lean"
    if(family=="binary")src="stdlib"
    if(family=="list" && a[1]~/^List\.rocq_/)src=a[1]~/^List\.rocq_mc_/?"mathcomp":"stdlib"
    if(n==3 && (a[1]=="lean" || a[1]=="rocq")) {
        name=a[2]
        if(src=="stdlib" && name~/\.ext_Stdlib_d/){
            sub(/^Stdlib\.Arith\.PeanoNat\.Nat\./,"Nat.",name)
            sub(/^Stdlib\.NArith\.BinNat\.N\./,"BN.",name)
            sub(/^Stdlib\.PArith\.BinPos\.Pos\./,"Pos.",name)
            sub(/^Stdlib\.ZArith\.BinInt\.Z\./,"Z.",name)
            sub(/^Stdlib\.Bool\.Bool\./,"Bool.",name)
            name=id(src,name)
        }
    }
    else if(n==2) name=id(src,a[1])
    else stop("bad diagnostic")
    mark(src,name,path~/unsupported$/?"decode":"translate",a[n])
    next
}
path=="aliases" {
    target=NF==5?$4 "/" id($4,$5):"-"
    mark($1,id($1,$2),"alias",$3,target);next
}
# Historical discovery is not evidence. Keep its short ID for retries.
path=="drafts" && drafting {
    if(NF!=3 || length(published) || $3!~/^law math_/ || $3!~/;$/)stop("invalid draft")
    mark($1,id($1,$2),"draft","unverified",$2);next
}
path=="candidates" {
    if(NF!=3 || length(published))stop("invalid historical candidate")
    mark($1,id($1,$2),"candidate","unverified",$2);next
}
path=="review" {mark($1,id($1,$2),"review","replayed");next}
path=="rejected" {mark($2,id($2,$3),"proof",$1);next}
{stop("unknown input")}
END {
    if(invalid)exit 2
    for(k in file)if(!(k in taken))stop("unaccounted record")
    for(k in published)if(!(k in taken))stop("missing publication")
}
