# Best-effort source navigation only. Ignore nested comments and string contents.
function sentence(    s,k,id) {
    s=clean
    gsub(/[[:space:]]+/, " ", s)
    sub(/^ +/, "", s)
    sub(/\.$/, "", s)
    while (sub(/^(#\[[^]]*\]|Local|Global|Polymorphic|Monomorphic|Program|Time|Export|Private) +/, "", s)) {}
    split(s,words," ")
    k=words[1]
    if (k ~ /^(Qed|Defined|Admitted|Abort|Save)$/) {
        if (capture) {
            if (k ~ /^(Admitted|Abort)$/) incomplete=1
            output=output substr($0,from,i-from+1)
            capture=0
        }
        location=""
    } else if (k ~ /^(Lemma|Theorem|Fact|Corollary|Proposition|Remark|Example|Definition|Fixpoint|CoFixpoint|Inductive|CoInductive|Record|Class|Instance|Axiom|Parameter)$/) {
        id=words[2]
        sub(/[^a-zA-Z0-9_'].*/, "", id)
        if (id=="") return
        location=id
        if (mode=="module") print start,k,id
        if (capture) {incomplete=1; capture=0}
        if (id==target) {
            hits++
            where=where FILENAME ":" start "\n"
            output=raw
            if (mode=="proof") {capture=1; from=i+1}
        }
    }
}
FNR==1 {
    if (capture) incomplete=1
    capture=depth=quoted=0
    clean=raw=""
}
mode=="location" && FNR>line {exit}
{
    from=1
    for (i=1;i<=length($0);i++) {
        c=substr($0,i,1)
        pair=substr($0,i,2)
        if (!quoted && pair=="(*") {
            depth++; i++
            if(clean!="") {raw=raw pair; clean=clean " "}
            continue
        }
        if (depth) {
            if (pair=="*)") {depth--; i++; c=pair}
            if (clean!="") raw=raw c
            continue
        }
        if (clean=="" && c ~ /[[:space:]]/) continue
        if (clean=="") start=FNR
        raw=raw c
        if (c=="\"") quoted=!quoted
        clean=clean (quoted?"_":c)
        if (!quoted && c=="." && (i==length($0) || substr($0,i+1,1) ~ /[[:space:]]/ || substr($0,i+1,2)=="(*")) {
            sentence()
            clean=raw=""
        }
    }
    if (clean!="") {clean=clean " "; raw=raw "\n"}
    if (capture) output=output substr($0,from) "\n"
}
END {
    if (mode=="location") {if(location!="") print location; exit}
    if (mode=="module") exit
    if (hits!=1 || capture || incomplete) {
        print "Expected one complete declaration or proof for " target ". Matches: " (hits+0) > "/dev/stderr"
        if (hits) printf "%s",where > "/dev/stderr"
        exit 1
    }
    print output
}
