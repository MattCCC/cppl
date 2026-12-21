# Reconstruct the shrinking batch used by ports/general-replay.sh.
# Quoted identifiers in C++ diagnostics can be locals, not Law names.
# Only a rejection matching the entire audited record can be reported.
BEGIN { FS=OFS="\t" }
FILENAME==ARGV[1] {
    if (NF!=4 || $3 in rejected) exit 2
    rejected[$3]=$0
    next
}
function report(record, category, message, diagnostic,    part,id,expected,prefix) {
    if (split(record,part,FS)!=3) exit 2
    id=part[2]
    expected=category FS record
    if (!(id in rejected) || rejected[id]!=expected) exit 2
    delete rejected[id]
    if (message ~ /^mathematical declaration '/) {
        prefix="mathematical declaration '" id "': "
        if (index(message,prefix)!=1) exit 2
        message=substr(message,length(prefix)+1)
        sub(/ at '[^']*'$/,"",message)
    }
    if (!length(message)) exit 2
    print id,message,diagnostic
}
function batch(file,   part,n,i,rc,line,round,diagnostic,num,err,seen,reason,msg,items,keep,record) {
    part=file
    if (!sub(/\.work\/diagnosed$/,"",part)) exit 2
    while ((rc=(getline line < part))>0) items[++n]=line
    close(part)
    if (rc<0 || n==0 || n>128) exit 2
    while ((rc=(getline record < file))>0) {
        diagnostic=part ".work/diagnostics." (++round)
        if (index(record,"resource-limit" FS)==1) {
            if (n!=1 || record!="resource-limit" FS items[1]) exit 2
            report(items[1],"resource-limit","resource-limit",diagnostic)
            n=0
            continue
        }
        delete reason
        delete msg
        while ((rc=(getline line < diagnostic))>0) {
            if (line!~/^batch\.cpp:[0-9]+:[0-9]+: error \[/) continue
            split(line,num,":")
            i=num[2]+0
            if (i<1 || i>n) exit 2
            split(line,err,/[][]/)
            reason[i]=err[2]
            sub(/^batch\.cpp:[0-9]+:[0-9]+: error \[[^]]+\]: /,"",line)
            msg[i]=line
        }
        close(diagnostic)
        if (rc<0 || !length(reason)) exit 2
        keep=seen=0
        for (i=1;i<=n;i++) {
            if (!(i in reason)) {
                items[++keep]=items[i]
                continue
            }
            if (seen++ && (getline record < file)!=1) exit 2
            if (record!=reason[i] FS items[i]) exit 2
            report(items[i],reason[i],msg[i],diagnostic)
        }
        n=keep
    }
    close(file)
    if (rc<0) exit 2
}
{ batch($0) }
END { if (length(rejected)) exit 2 }
