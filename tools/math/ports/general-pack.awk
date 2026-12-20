# Compact data rows in the pinned environment order. A module record
# plus byte range identifies the original D1 declaration, including proofs'
# dependency lists. No shell evaluation of any archive field.
function fail() { print "inconsistent general archive at row " NR > "/dev/stderr"; exit 2 }
function readref() {
    more=(getline ref < "references.tsv")
    if(more<0 || (more && split(ref,r,FS)!=4))fail()
}
function pull(file,fields,n) {
    if((getline line < file)!=1 || split(line,fields,FS)!=n || fields[1]!=$1) fail()
}
BEGIN {
    FS=OFS="\t"
    if(mode=="pack")readref()
    else if(mode!="open")fail()
}
mode=="pack" {
    if(NF!=7)fail()
    pull("sources.tsv",s,4)
    head=levels=roles=binders=law=refs="-"
    if($2=="unsupported" || $2=="excluded"){
        pull("blocked.tsv",b,4)
        if(b[2]!=$3 || b[4]!=$4)fail()
        head=b[3]
    }
    if($2=="native-syntax" || $2=="requires-model"){
        pull("binders.tsv",t,4)
        pull("laws.tsv",l,2)
        levels=t[2];roles=t[3];binders=t[4];law=l[2]
        while(more && r[1]==$1) {
            refs=(refs=="-"?"":refs " ") r[2] " " r[3] " " r[4]
            readref()
        }
    }
    print $1,s[2],s[3],s[4],$2,$3,$4,$7,head,levels,roles,binders,law,refs
    next
}
mode=="open" {
    if(NF!=14 || $3!=source || $4<=0)fail()
    print $1,$2,$3,$4 > "sources.tsv"
    source+=$4
    bytes=0
    if($5=="unsupported" || $5=="excluded")
        print $1,$6,$9,$7 > "blocked.tsv"
    if($5=="native-syntax" || $5=="requires-model"){
        if($13!~/^law math_Lean(Esc)?_/)fail()
        print $1,$10,$11,$12 > "binders.tsv"
        print $1,$13 > "laws.tsv"
        bytes=length($1)+length($13)+2
        if($14!="-"){
            n=split($14,v," ")
            if(n%3)fail()
            for(i=1;i<=n;i+=3)print $1,v[i],v[i+1],v[i+2] > "references.tsv"
        }
    }
    print $1,$5,$6,$7,cursor+0,bytes,$8 > "index.tsv"
    cursor+=bytes
}
END {
    if(NR!=279034)fail()
    if(mode=="pack" && (more || (getline line < "sources.tsv")!=0 ||
        (getline line < "binders.tsv")!=0 || (getline line < "laws.tsv")!=0 ||
        (getline line < "blocked.tsv")!=0))fail()
}
