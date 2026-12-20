# Join with previous diagnostic history only. No status is promoted to proven.
BEGIN {FS=OFS="\t"}
function fail(s){print s,FILENAME,FNR > "/dev/stderr"; invalid=1;exit 2}
FILENAME==ARGV[1] {
    if(NF!=6 || prior[$3,$4]!="")fail("historical record")
    prior[$3,$4]=$1 "/" $2
    next
}
FILENAME==ARGV[2] {
    if(NF!=6 || outcome[$3,$4]!="")fail("outcome")
    outcome[$3,$4]=$1 "/" $2
    next
}
FILENAME==ARGV[3] || FILENAME==ARGV[4] {
    if(seen[$1,$2]++)fail("duplicate target")
    if(FILENAME==ARGV[3]){
        if(NF!=3)fail("target")
        status[$1,$2]="unverified"
    }else{
        if(NF<3 || NF>5)fail("alias")
        status[$1,$2]=$3
    }
    next
}
{
    if(NF!=14 || count[$1,$2]++)fail("invalid shard")
    key=$1 SUBSEP $2
    old=prior[key]; delete prior[key]
    if(old=="")fail("unknown source key")
    first=outcome[key];delete outcome[key]
    if(first=="")first="deferred/namespace"
    kind=status[key];delete status[key]
    route=($13=="-"?"direct":(first=="draft/unverified"?"adapter":"blocked"))
    if(route=="blocked"){
        if(kind!="")fail("blocked target")
        if($13=="data")kind="definition"
        else if($7~/(^|,)(unsupported|polymorphic|sort)(,|$)/)kind="extraction"
        else if($7~/(^|,)external(,|$)/)kind="external"

        else if($13~/(^|,)(type|instance|proposition|function|binder-domain)(,|$)/)kind="binder"
        else if($13~/definedness|natural-subtraction/)kind="definedness"
        else kind="expression"
    }else if(!kind)fail("missing target")
    print $1,$2,kind,route,first,old,$7,$8,$9,$13,$3,$4 > "queue.tsv"
    if(route=="blocked" && kind!="definition"){
        words=split($14,slots,",")
        for(j=1;j<=words;j++)if(slots[j]!="-")hits[slots[j]]++
    }
    totals[kind,route]++
    n++
    if($10~/^Mathlib\./)mathlib++
}
END {
    if(invalid)exit 2
    if(length(status) || length(outcome) || n!=296619 || mathlib!=230560)fail("incomplete coverage")
    for(k in hits)print hits[k],k > "gaps.tsv"
    for(k in totals){
        split(k,keypair,SUBSEP)
        print keypair[1],keypair[2],totals[k]
    }
}
