# Preserve each Vector index as a domain constraint. Formal terms are
# authenticated before any erased proof argument is projected away.
BEGIN {
    sortOf["s"]="@Seq<@Z>";sortOf["e"]="@Z";sortOf["n"]=sortOf["i"]="@N"
    sortOf["f"]="@Map<@Z,@Z>";sortOf["p"]="@Set<@Z>"
}
function resetFamily(){
    fresh=serial=0
    delete lengthAt;delete lawful;delete body;delete len;delete pushed
    delete totals
    natMode=($5!~/ u:[^ ]+\+1 /)
    sortOf["s"]=natMode?"@Seq<@N>":"@Seq<@Z>"
    empty=natMode?zero:"@Z(0)"
}
function instance(n,d,   i){
    if(op[n]=="NeZero"){
        check(arg(n,1),"Nat")
        requireOp(arg(n,2),"Zero.ofOfNat0")
        premise(bin(natural(arg(n,3),d),"!=",zero))
        return "nz"
    }
    if(op[n]=="DecidableEq"){ref(arg(n,1),d,"T");return "D"}
    if(op[n]=="BEq"){ref(arg(n,1),d,"T");return "B"}
    if(op[n]=="LawfulBEq"){
        i=ref(arg(n,2),d,"B");lawful[i]=1;return "L"
    }
    unsupported(n)
}
function equality(n,d,   i){
    if(op[n]=="instBEqOfDecidableEq"){
        if(natMode){requireOp(arg(n,2),"instDecidableEqNat");return}
        ref(arg(n,2),d,"D");return
    }
    i=ref(n,d,"B")
    if(!lawful[i])reject("unlawful-equality")
}
function carrier(n,d){
    if(natMode)check(n,"Nat")
    else ref(n,d,"T")
}
function binder(n,d,    f,i,t){
    constraint="";i=d+1;f=op[n]
    if(f=="Nat")return "n"
    if(f=="Fin"){
        constraint=bin("i" i,"<",natural(arg(n,1),d))
        return "i"
    }
    if(token[n]~/^v:/ && role[slot(n,d)]=="T")return "e"
    if(f=="pi" && op[arg(n,1)]=="Fin" && token[arg(n,2)]~/^v:/){
        if(substr(token[arg(n,2)],3)==0)reject("dependent-codomain")
        ref(arg(n,2),d+1,"T")
        lengthAt[i]=natural(arg(arg(n,1),1),d)
        constraint=bin("size(s" i ")","==",lengthAt[i])
        return "s"
    }
    if(f=="Vector" || f=="List" || f=="Array"){
        carrier(arg(n,1),d)
        lengthAt[i]="size(s" i ")"
        if(f=="Vector"){
            t=natural(arg(n,2),d)
            constraint=bin(lengthAt[i],"==",t)
            lengthAt[i]=t
        }
        return "s"
    }
    if(f=="pi" && token[arg(n,1)]~/^v:/ && role[slot(arg(n,1),d)]=="T"){
        if(op[arg(n,2)]=="Bool")return "p"
        if(token[arg(n,2)]~/^v:/ && substr(token[arg(n,2)],3)>0){
            ref(arg(n,2),d+1,"T")
            return "f"
        }
    }
    return ""
}
function make(l,x,    i){
    if(length(l)+length(x)>2000 || ++serial>256)reject("size")
    i=serial;len[i]=l;body[i]=x;return i
}
# The placeholder is disjoint from generated names. Avoid regexp replacement
# semantics for '&' in a nested index expression.
function readAt(a,j,    p,i,n,x){
    n=split(body[a],p,"~");x=p[1]
    if((n-1)*length(j)+length(x)>2048)reject("size")
    for(i=2;i<=n;i++)x=x j p[i]
    return x
}
function app(n,d,x,    f,a,b){
    f=op[n]
    if(f=="var")return mapValue(ref(n,d,"f"),x,x)
    if(f=="id")return x
    if(natMode && f=="Nat.succ")return bin(x,"+",one)
    if(f=="lambda"){
        carrier(arg(n,1),d)
        a=arg(n,2)
        if(token[a]=="v:0")return x
        if(!natMode && token[a]~/^v:/)return ref(a,d+1,"e")
        if(natMode && (op[a]=="HAdd.hAdd" || op[a]=="HSub.hSub") && token[arg(a,6)]=="v:0"){
            requireOp(arg(a,4),op[a]=="HAdd.hAdd"?"instHAdd":"instHSub")
            requireOp(arg(arg(a,4),2),op[a]=="HAdd.hAdd"?"instAddNat":"instSubNat")
            role[d+1]="local"
            b=natural(arg(a,5),d+1)
            return op[a]=="HAdd.hAdd"?bin(b,"+",x):minus(b,x)
        }
    }
    if(f=="Function.comp")return app(arg(n,4),d,app(arg(n,5),d,x))
    unsupported(n)
}
function fin(n,d){
    if(op[n]=="var")return ref(n,d,"i")
    if(op[n]=="Fin.mk")return natural(arg(n,2),d)
    if(op[n]=="Fin.cast")return fin(last(n,0),d)
    unsupported(n)
}
function otherNat(n,d,   f,s){
    f=op[n]
    if(f=="Fin.val")return fin(arg(n,2),d)
    if(f=="Array.size" || f=="List.length"){
        s=sequence(arg(n,2),d)
        return len[s]
    }
    if(f=="Nat.pred")return minus(natural(arg(n,1),d),one)
    if(f~/^(Vector|Array|List)\.countP?$/)return tally(n,d)
    if(natMode && (f=="GetElem.getElem" || f=="Vector.get"))return element(n,d)
    unsupported(n)
}
function scalar(n,d){return natMode?natural(n,d):element(n,d)}
# Prefix counts are auxiliary mathematical sequences. Never move a local
# quantifier's sequence or predicate into the outer law's premises.
function countSteps(l,c,p,    init,step){
    init=bin(bin("size(" c ")","==",bin(l,"+",one)),"&&",bin("at(" c ", " zero ")","==",zero))
    step=bin("at(" c ", (j + " one "))","==",bin("at(" c ", j)","+",cond(p,one,zero)))
    return bin(init,"&&",quant("forall","@N","j",bin(bin("j","<",l),"->",step)))
}
function tally(n,d,    f,s,l,x,p,k,c){
    if(d!=outerDepth)reject("nested-count")
    f=op[n];s=sequence(last(n,0),d);l=len[s];x=readAt(s,"j")
    if(f~/countP$/)p="contains(" ref(last(n,1),d,"p") ", " x ")"
    else {
        equality(last(n,2),d)
        p=bin(x,"==",scalar(last(n,1),d))
    }
    k=l "|" p
    if(!(k in totals)){
        c="prefix" ++fresh;totals[k]=c
        parameter("@Seq<@N>",c)
        premise(countSteps(l,c,p))
    }
    return "at(" totals[k] ", " l ")"
}
function indexing(n,d,opt,    t,i,f){
    t=op[arg(n,1)];i=arg(n,5)
    if(opt && op[i]=="instGetElem?OfGetElemOfDecidable"){
        requireOp(arg(arg(arg(i,6),2),2),"Nat.decLt")
        i=arg(i,5)
    }
    if(t=="Vector")requireOp(i,"Vector.instGetElemNatLt")
    else if(t=="Array")requireOp(i,opt?"Array.instGetElem?NatLtSize":"Array.instGetElemNatLtSize")
    else if(t=="List")requireOp(i,opt?"List.instGetElem?NatLtLength":"List.instGetElemNatLtLength")
    else reject("index-type")
    check(arg(n,2),"Nat")
    return sequence(arg(n,6),d)
}
function branch(n,d,    x){
    check(n,"lambda");role[d+1]="proof"
    return scalar(arg(n,2),d+1)
}
function element(n,d,    f,s,i,a,b,c){
    f=op[n]
    if(f=="var"){
        if(ar[n]==1){
            if(role[slot(arg(n,0),d)]=="s")
                return "at(" ref(arg(n,0),d,"s") ", " fin(arg(n,1),d) ")"
            return app(arg(n,0),d,element(arg(n,1),d))
        }
        return ref(n,d,"e")
    }
    if(f=="GetElem.getElem"){
        s=indexing(n,d,0)
        return readAt(s,natural(arg(n,7),d))
    }
    if(f=="Vector.get")return readAt(sequence(arg(n,3),d),fin(arg(n,4),d))
    if(f=="Vector.back" || f=="Array.back"){
        s=sequence(arg(n,f=="Vector.back"?4:2),d)
        return readAt(s,minus(len[s],one))
    }
    if(f=="ite" || f=="dite"){
        c=prop(arg(n,2),d,0)
        if(f=="dite"){
            a=branch(arg(n,4),d);b=branch(arg(n,5),d)
        }else{
            a=scalar(arg(n,4),d);b=scalar(arg(n,5),d)
        }
        return cond(c,a,b)
    }
    unsupported(n)
}
function append(a,b){
    return make(bin(len[a],"+",len[b]),cond(bin("~","<",len[a]),body[a],readAt(b,bin("~","-",len[a]))))
}
function sequence(n,d,    f,t,a,b,x,y,i,j,k,l,v,m){
    f=op[n]
    if(f=="var"){
        v=ref(n,d,"s")
        return make(lengthAt[slot(n,d)],"at(" v ", ~)")
    }
    if(f=="List.nil")return make(zero,empty)
    if(f=="List.cons"){
        a=sequence(arg(n,3),d)
        return make(bin(one,"+",len[a]),cond(bin("~","==",zero),scalar(arg(n,2),d),readAt(a,bin("~","-",one))))
    }
    if(f=="Vector.singleton")return make(one,scalar(arg(n,2),d))
    if(f~/^(Vector|Array|List)\.range$/)return make(natural(arg(n,1),d),"~")
    if(f=="Vector.range'" || f=="Array.range'")return make(natural(arg(n,2),d),bin(natural(arg(n,1),d),"+",bin(natural(arg(n,3),d),"*","~")))
    if(f~/^(Vector|Array|List)\.ofFn$/)return sequence(arg(n,3),d)
    if(f=="ite" || f=="dite"){
        x=prop(arg(n,2),d,0)
        if(f=="dite"){
            check(arg(n,4),"lambda");check(arg(n,5),"lambda")
            role[d+1]="proof"
            a=sequence(arg(arg(n,4),2),d+1);b=sequence(arg(arg(n,5),2),d+1)
        }else{
            a=sequence(arg(n,4),d);b=sequence(arg(n,5),d)
        }
        l=len[a]==len[b]?len[a]:cond(x,len[a],len[b])
        return make(l,cond(x,body[a],body[b]))
    }
    if(f~/^(Vector\.to(Array|List)|Array\.toList|List\.toArray|Array\.mk)$/)
        return sequence(last(n,0),d)
    if(f=="Vector.mk" || f=="Vector.cast"){
        a=sequence(arg(n,f=="Vector.mk"?3:5),d)
        return make(natural(arg(n,2),d),body[a])
    }
    if(f=="HAppend.hAppend"){
        i=arg(n,4)
        if(op[arg(n,1)]=="Vector")requireOp(i,"Vector.instHAppendHAddNat")
        else {
            requireOp(i,"instHAppendOfAppend")
            if(op[arg(n,1)]!~/^(Array|List)$/)reject("append")
            requireOp(arg(i,2),op[arg(n,1)] ".instAppend")
        }
        return append(sequence(arg(n,5),d),sequence(arg(n,6),d))
    }
    if(f!~/^(Vector|Array|List)\./)unsupported(n)
    v=f~/^Vector\./;t=f;sub(/^[^.]+\./,"",t)
    if(t=="replicate")return make(natural(arg(n,2),d),scalar(arg(n,3),d))
    if(t=="map"){
        a=sequence(last(n,0),d)
        return make(len[a],app(last(n,1),d,body[a]))
    }
    if(t=="take" || t=="drop"){
        a=sequence(arg(n,f~/^List\./?3:ar[n]-1),d)
        i=natural(arg(n,f~/^List\./?2:ar[n]),d)
        if(t=="take")return make(minmax(i,len[a],"min"),body[a])
        return make(minus(len[a],i),readAt(a,bin(i,"+","~")))
    }
    if(t!~/^(push|pop|dropLast|reverse|tail|extract|set|setIfInBounds|swap|insertIdx|eraseIdx)$/)unsupported(n)
    m=v?3:2
    a=sequence(arg(n,m),d);l=len[a]
    if(t=="push"){
        b=make(bin(l,"+",one),cond(bin("~","<",l),body[a],scalar(arg(n,m+1),d)))
        pushed[b]=l
        return b
    }
    if(t=="pop" || t=="dropLast")return make(minus(l,one),body[a])
    if(t=="tail")return make(minus(l,one),readAt(a,bin(one,"+","~")))
    if(t=="reverse")return make(l,readAt(a,minus(minus(l,one),"~")))
    i=natural(arg(n,m+1),d)
    if(t=="extract"){
        j=natural(arg(n,m+2),d)
        return make(minus(minmax(j,l,"min"),i),readAt(a,bin(i,"+","~")))
    }
    if(t=="set" || t=="setIfInBounds")
        return make(l,cond(bin(i,"==","~"),scalar(arg(n,m+2),d),body[a]))
    if(t=="swap"){
        j=natural(arg(n,m+2),d)
        return make(l,cond(bin("~","==",i),readAt(a,j),cond(bin("~","==",j),readAt(a,i),body[a])))
    }
    # List insertion and erasure also admit out-of-bounds inputs.
    if(!v && f~/^List\./)reject("total-list-edit")
    if(t=="eraseIdx")return make(minus(l,one),cond(bin("~","<",i),body[a],readAt(a,bin("~","+",one))))
    x=scalar(arg(n,m+2),d)
    return make(bin(l,"+",one),cond(bin("~","<",i),body[a],cond(bin("~","==",i),x,readAt(a,bin("~","-",one)))))
}
function member(a,x,    j){
    j="pos" ++fresh
    return quant("exists","@N",j,bin(bin(j,"<",len[a]),"&&",bin(readAt(a,j),"==",x)))
}
function same(a,b,top,    j,p,e,l){
    j="pos" ++fresh
    # Split the successor domain into its prefix and final position.
    # Retain both comparisons even when one side happens to simplify.
    if((a in pushed) && (b in pushed) && pushed[a]==pushed[b]){
        l=pushed[a]
        p=bin(bin(j,"<",l),"->",bin(readAt(a,j),"==",readAt(b,j)))
        return bin(quant("forall","@N",j,p),"&&",bin(readAt(a,l),"==",readAt(b,l)))
    }
    p=bin(j,"<",len[a])
    if(len[a]!=len[b])p=bin(p,"&&",bin(j,"<",len[b]))
    e=bin(p,"->",bin(readAt(a,j),"==",readAt(b,j)))
    if(top)parameter("@N",j)
    else e=quant("forall","@N",j,e)
    return len[a]==len[b]?e:bin(bin(len[a],"==",len[b]),"&&",e)
}
function option(n,d,    f,s,i,k,a,b,c){
    f=op[n];k=++fresh
    if(f=="Option.none"){has[k]="false";val[k]=empty}
    else if(f=="Option.some"){has[k]="true";val[k]=scalar(arg(n,2),d)}
    else if(f=="GetElem?.getElem?"){
        s=indexing(n,d,1);i=natural(arg(n,7),d)
        has[k]=bin(i,"<",len[s]);val[k]=readAt(s,i)
    }else if(f=="ite" || f=="dite"){
        c=prop(arg(n,2),d,0)
        if(f=="dite"){
            check(arg(n,4),"lambda");check(arg(n,5),"lambda")
            role[d+1]="proof"
            a=option(arg(arg(n,4),2),d+1);b=option(arg(arg(n,5),2),d+1)
        }else{
            a=option(arg(n,4),d);b=option(arg(n,5),d)
        }
        has[k]=bin(bin(c,"&&",has[a]),"||",bin(neg(c),"&&",has[b]))
        val[k]=cond(c,val[a],val[b])
    }else if(f=="Vector.back?" || f=="Array.back?" || f=="List.getLast?"){
        s=sequence(last(n,0),d)
        has[k]=bin(zero,"<",len[s]);val[k]=readAt(s,minus(len[s],one))
    }else unsupported(n)
    return k
}
function sameOption(a,b,   x,y,e){
    x=has[a];y=has[b]
    if(x=="false" || y=="false")return neg(x=="false"?y:x)
    e=bin(val[a],"==",val[b])
    if(x=="true" || y=="true")return bin(x=="true"?y:x,"&&",e)
    return bin(iff(x,y),"&&",bin(bin(x,"&&",y),"->",e))
}
function boolean(n,d,    f,s,i,b,m){
    f=op[n]
    if(f=="Bool.true" || f=="Bool.false")return substr(f,6)
    if(f=="Bool.and" || f=="Bool.or")return bin(boolean(arg(n,1),d),f=="Bool.and"?"&&":"||",boolean(arg(n,2),d))
    if(f=="Bool.not")return neg(boolean(arg(n,1),d))
    if(f=="BEq.beq"){
        equality(arg(n,2),d)
        return bin(scalar(arg(n,3),d),"==",scalar(arg(n,4),d))
    }
    if(f=="ite"){
        b=prop(arg(n,2),d,0)
        return bin(bin(b,"&&",boolean(arg(n,4),d)),"||",bin(neg(b),"&&",boolean(arg(n,5),d)))
    }
    if(f=="var" && ar[n]==1)return "contains(" ref(arg(n,0),d,"p") ", " scalar(arg(n,1),d) ")"
    if(f~/^(Vector|Array|List)\.(any|all)$/){
        s=sequence(arg(n,f~/^Vector/?3:2),d)
        if(f~/^Array/ && (natural(arg(n,4),d)!=zero || natural(arg(n,5),d)!=len[s]))reject("array-range")
        m=ref(arg(n,f~/^Vector/?4:3),d,"p");i="pos" ++fresh
        b="contains(" m ", " readAt(s,i) ")"
        return quant(f~/any$/?"exists":"forall","@N",i,bin(bin(i,"<",len[s]),f~/any$/?"&&":"->",b))
    }
    if(f=="Vector.contains"){
        equality(arg(n,3),d)
        return member(sequence(arg(n,4),d),scalar(arg(n,5),d))
    }
    unsupported(n)
}
# Equal multiplicity at each value, witnessed by two bounded prefix runs.
function counts(s,c,v){
    return countSteps(len[s],c,bin(readAt(s,"j"),"==",v))
}
function permutation(a,b,top,    v,x,y,p){
    if(natMode)reject("perm-carrier")
    v="item" ++fresh;x="left" fresh;y="right" fresh
    p=bin("at(" x ", " len[a] ")","==","at(" y ", " len[b] ")")
    p=quant("exists","@Seq<@N>",y,bin(counts(b,y,v),"&&",p))
    p=quant("exists","@Seq<@N>",x,bin(counts(a,x,v),"&&",p))
    if(top){parameter("@Z",v);return p}
    return quant("forall","@Z",v,p)
}
function otherProp(n,d,top,    f,t,a,b,x,y,r){
    f=op[n]
    if(f~/^(Vector|List|Array)\.Perm$/)return permutation(sequence(last(n,1),d),sequence(last(n,0),d),top)
    if(f=="GT.gt"){
        check(arg(n,1),"Nat");requireOp(arg(n,2),"instLTNat")
        return bin(natural(arg(n,4),d),"<",natural(arg(n,3),d))
    }
    if(f=="Membership.mem"){
        t=op[arg(n,2)]
        if(t!~/^(List|Array|Vector)$/)reject("collection")
        requireOp(arg(n,3),t ".instMembership")
        return member(sequence(arg(n,4),d),scalar(arg(n,5),d))
    }
    if(f!="Eq" && f!="Ne")unsupported(n)
    t=op[arg(n,1)];a=arg(n,2);b=arg(n,3)
    if(t~/^(List|Array|Vector)$/)r=same(sequence(a,d),sequence(b,d),top && f=="Eq")
    else if(t=="Option"){
        carrier(arg(arg(n,1),1),d)
        r=sameOption(option(a,d),option(b,d))
    }else if(t=="Bool"){
        x=boolean(a,d);y=boolean(b,d)
        r=y=="true"?x:(y=="false"?neg(x):iff(x,y))
    }else if(t=="Fin")r=bin(fin(a,d),"==",fin(b,d))
    else unsupported(arg(n,1))
    return f=="Eq"?r:neg(r)
}
