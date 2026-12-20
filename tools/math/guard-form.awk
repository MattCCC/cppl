# Re-express only complete, parenthesized propositions from the generated
# grammar. Never distribute, erase or move a premise. Leave atoms intact.
BEGIN{
    FS=OFS="\t"
    if(!trial){
        readForms(manifest,1)
        if(implications!="")readForms(implications,2)
        if(alternatives!="")readForms(alternatives,0)
    }
}
function readForms(path,mode,    key,n,status,fields,kind){
    while((status=getline key < path)>0){
        kind=mode
        if(!kind){
            if(split(key,fields,"\t")!=2 || fields[2]!~/^(disjunction|dual|quantified|ordered)$/)exit 2
            kind=fields[2]=="disjunction"?3:(fields[2]=="dual"?4:(fields[2]=="quantified"?5:6))
            key=fields[1]
        }
        if(key!~/^(List|Nat|Z|Bool|BitVec|Pos|Fin|IntervalInt|Finset|Set|Function|Option|Generic(Int|Nat|Bool|Set))\.[a-zA-Z0-9_]+$/ ||
           (key in enabled))exit 2
        enabled[key]=kind
        n++
    }
    if(status<0 || !n || close(path)!=0)exit 2
}
function splitProp(s,p,    i,c,n,k,op,depth,width){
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
        if(op=="&&" || op=="||" || op=="->" ||
           (ordered && (op=="==" || op=="!=" || op=="<=" || op=="< "))){
            if(k)return 0
            width=op=="< "?3:4
            if(substr(s,i+width-1,1)!=" ")return 0
            k=i
        }
    }
    if(!k || depth!=0)return 0
    p[1]=substr(s,2,k-2);p[2]=substr(s,k+1,2);p[3]=substr(s,k+width,n-k-width)
    return 1
}
# These are short-circuit identities. The same guard controls the same
# right operand. In particular, never turn an equivalence into eager
# equality here, since an operand can contain a guarded lookup.
function convert(s,d,    p,a,b,i){
    if(d>40)return s
    if(s~/^\((forall|exists) \([^)]+\) \{ .* \}\)$/){
        i=index(s," { ")+3
        if(quantified){
            # Negate the complete body. Keep guards, domains and binder
            # order intact even when the body includes partial lookups.
            a=substr(s,1,i-1)
            if(!sub(/^\(forall /,"(exists ",a))sub(/^\(exists /,"(forall ",a)
            return "(!" a "(!" convert(substr(s,i,length(s)-i-2),d+1) ") }))"
        }
        return substr(s,1,i-1) convert(substr(s,i,length(s)-i-2),d+1) " })"
    }
    if(!splitProp(s,p)){
        if(substr(s,1,2)=="(!" && substr(s,length(s))==")")
            return "(!" convert(substr(s,3,length(s)-3),d+1) ")"
        return s
    }
    if(ordered){
        # Compare whole scalar terms. Never descend into the conditions
        # guarding subtraction, division or modulo inside either term.
        a=p[1];b=p[3]
        if(p[2]=="==")return "((" a " <= " b ") && (" b " <= " a "))"
        if(p[2]=="!=")return "((" a " < " b ") || (" b " < " a "))"
        if(p[2]=="<=")return "(!(" b " < " a "))"
        if(p[2]=="< ")return "(!(" b " <= " a "))"
    }
    a=convert(p[1],d+1);b=convert(p[3],d+1)
    if(quantified || ordered)return "(" a " " p[2] " " b ")"
    if(dual){
        if(p[2]=="->")return "(!(" a " && (!" b ")))"
        if(p[2]=="&&")return "(!((!" a ") || (!" b ")))"
        return "(!((!" a ") && (!" b ")))"
    }
    if(disjunction && p[2]=="->")return "((!" a ") || " b ")"
    if(conditional || disjunction){
        if(p[2]=="->")return "(" a " ? " b " : true)"
        return "(" a " " p[2] " " b ")"
    }
    if(p[2]=="->")return "((!" a ") || " b ")"
    if(p[2]=="&&")return "(" a " ? " b " : false)"
    return "(" a " ? true : " b ")"
}
{
    if(NF!=(tagged?3:2))exit 2
    id=$(NF-1)
    if(!trial && !(id in enabled)){print;next}
    if(!trial){
        conditional=enabled[id]==2
        disjunction=enabled[id]==3
        dual=enabled[id]==4
        quantified=enabled[id]==5
        ordered=enabled[id]==6
    }
    if(ordered && ($NF!~/^law math_(GenericInt|GenericNat|Nat|Z|Pos|Fin)_[A-Za-z0-9_]+\(@[ZN] [a-zA-Z0-9_]+(, @[ZN] [a-zA-Z0-9_]+)*\) / ||
                   $NF~/forall|exists|at\(/)){
        if(trial)next
        exit 2
    }
    if(!match($NF,/ proves \(/) || substr($NF,length($NF)-1)!=");")exit 2
    pos=RSTART+RLENGTH
    out=substr($NF,1,pos-1) convert(substr($NF,pos,length($NF)-pos-1),0) ");"
    if(out!=$NF && length(out)<=2048){$NF=out;print}
    else if(!trial)exit 2
}
