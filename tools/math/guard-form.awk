# Re-express only complete, parenthesized propositions from the generated
# grammar. Never distribute, erase or move a premise. Leave atoms intact.
BEGIN{
    FS=OFS="\t"
    if(!trial){
        while((getline key < manifest)>0)
            if(key!~/^List\.[a-zA-Z0-9_]+$/ || enabled[key]++)exit 2
        close(manifest)
        if(!length(enabled))exit 2
    }
}
function splitProp(s,p,    i,c,n,k,op,depth){
    n=length(s)
    if(substr(s,1,1)!="(" || substr(s,n,1)!=")")return 0
    for(i=2;i<n;i++){
        c=substr(s,i,1)
        if(c=="(" || c=="{")depth++
        if(c==")" || c=="}")depth--
        if(depth<0)return 0
        if(depth!=0 || c!=" ")continue
        op=substr(s,i+1,2)
        if(op=="? " || op==": ")return 0
        if((op=="&&" || op=="||" || op=="->") && substr(s,i+3,1)==" "){
            if(k)return 0
            k=i
        }
    }
    if(!k || depth!=0)return 0
    p[1]=substr(s,2,k-2);p[2]=substr(s,k+1,2);p[3]=substr(s,k+4,n-k-4)
    return 1
}
# These are short-circuit identities. The same guard controls the same
# right operand. In particular, never turn an equivalence into eager
# equality here, since an operand can contain a guarded lookup.
function convert(s,d,    p,a,b,i){
    if(d>40)return s
    if(s~/^\((forall|exists) \([^)]+\) \{ .* \}\)$/){
        i=index(s," { ")+3
        return substr(s,1,i-1) convert(substr(s,i,length(s)-i-2),d+1) " })"
    }
    if(!splitProp(s,p)){
        if(substr(s,1,2)=="(!" && substr(s,length(s))==")")
            return "(!" convert(substr(s,3,length(s)-3),d+1) ")"
        return s
    }
    a=convert(p[1],d+1);b=convert(p[3],d+1)
    if(p[2]=="->")return "((!" a ") || " b ")"
    if(p[2]=="&&")return "(" a " ? " b " : false)"
    return "(" a " ? true : " b ")"
}
{
    if(NF!=2)exit 2
    if(!trial && !($1 in enabled)){print;next}
    if(!match($2,/ proves \(/) || substr($2,length($2)-1)!=");")exit 2
    pos=RSTART+RLENGTH
    out=substr($2,1,pos-1) convert(substr($2,pos,length($2)-pos-1),0) ");"
    if(out!=$2 && length(out)<=2048)print $1,out
    else if(!trial)exit 2
}
