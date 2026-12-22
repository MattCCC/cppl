# Re-express only complete, parenthesized propositions from the generated
# grammar. The offset form opens a leading existential in place.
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
            if(split(key,fields,"\t")!=2 || fields[2]!~/^(disjunction|dual|quantified|ordered|offset)$/)exit 2
            kind=fields[2]=="disjunction"?3:(fields[2]=="dual"?4:(fields[2]=="quantified"?5:(fields[2]=="ordered"?6:7)))
            key=fields[1]
        }
        if(key!~/^(List|Nat|Z|Bool|BitVec|Pos|Fin|IntervalInt|Finset|Set|Function|Option|Generic(Int|Nat|Bool|Set))\.[a-zA-Z0-9_]+$/ ||
           (key in enabled))exit 2
        enabled[key]=kind
        n++
    }
    if(status<0 || !n || close(path)!=0)exit 2
}
function splitProp(s,p,    i,c,n,k,op,found,depth,width){
    n=length(s)
    if(substr(s,1,1)!="(" || substr(s,n,1)!=")")return 0
    for(i=2;i<n;i++){
        c=substr(s,i,1)
        if(c=="(" || c=="{")depth++
        if(c==")" || c=="}")depth--
        if(depth<0)return 0
        if(depth!=0 || c!=" ")continue
        op=substr(s,i+1,2)
        if(substr(s,i+1,3)=="==>")op="==>"
        if(op=="? " || op==": ")return 0
        if(op=="&&" || op=="||" || op=="==>" ||
           (ordered && (op=="==" || op=="!=" || op=="<=" || op=="< "))){
            if(k)return 0
            width=op=="< "?3:length(op)+2
            if(substr(s,i+width-1,1)!=" ")return 0
            k=i
            found=op
        }
    }
    if(!k || depth!=0)return 0
    p[1]=substr(s,2,k-2);p[2]=found;p[3]=substr(s,k+width,n-k-width)
    return 1
}
# ((exists n, P n) && H) ==> Q iff forall n, (P n && H) ==> Q.
# Only descend the left spine of conjunctions. Never open under negation,
# implication or another binder. Keep the remaining conjuncts byte-exact.
function openOffset(line,    start,end,s,p,body,tail,decl,i,c,depth,prefix){
    if(line!~/^law math_List_/ || line~/startIndex/)return ""
    start=index(line,") expects (")
    end=index(line,") proves (")
    if(!start || end<=start)return ""
    start+=length(") expects (")
    s=substr(line,start,end-start)
    while(splitProp(s,p)){
        if(p[2]!="&&")return ""
        tail=" && " p[3] ")" tail
        decl=decl "("
        s=p[1]
    }
    if(s!~/^\(exists \(@N offset\) \{ .* \}\)$/)return ""
    prefix=length("(exists (@N offset) { ")
    body=substr(s,1+prefix,length(s)-prefix-length(" })"))
    if(body~/[a-zA-Z0-9_]offset|offset[a-zA-Z0-9_]| offset,| offset\) *\{/ || !index(body,"offset"))return ""
    for(i=1;i<=length(body);i++){
        c=substr(body,i,1)
        if(c=="{")depth++
        if(c=="}" && --depth<0)return ""
    }
    if(depth)return ""
    gsub(/offset/,"startIndex",body)
    return substr(line,1,start-1-length(") expects (")) ", @N startIndex) expects (" decl body tail substr(line,end)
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
        if(p[2]=="==>")return "(!(" a " && (!" b ")))"
        if(p[2]=="&&")return "(!((!" a ") || (!" b ")))"
        return "(!((!" a ") && (!" b ")))"
    }
    if(disjunction && p[2]=="==>")return "((!" a ") || " b ")"
    if(conditional || disjunction){
        if(p[2]=="==>")return "(" a " ? " b " : true)"
        return "(" a " " p[2] " " b ")"
    }
    if(p[2]=="==>")return "((!" a ") || " b ")"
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
        exposeOffset=enabled[id]==7
    }
    if(exposeOffset){
        out=openOffset($NF)
        if(out!="" && length(out)<=2048){$NF=out;print}
        else if(!trial)exit 2
        next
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
