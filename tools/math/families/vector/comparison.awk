# Ordering codes are eq = 0, lt = 1, gt = 2. A missing entry denotes
# eq. An Ord dictionary alone supplies no reflexivity or symmetry law.
function orderParameter(n,d,k,    m,x,y){
    if(d!=outerDepth)reject("nested-comparator")
    m=k (d+1);x="left" (d+1);y="right" (d+1)
    orderCarrier[m]=ref(n,d,"T")
    if(k=="cmpOrd")parameter(sortOf[k],m)
    premise(quant("forall","@Z",x,quant("forall","@Z",y,bin(orderAt(m,x,y),"<","@N(3)"))))
    return k
}
function orderAt(m,x,y,    row){
    row="at(" m ", " x ")"
    return cond("contains(" m ", " x ")",mapValue(row,y,zero),zero)
}
function orderPremise(n,d,    m,x){
    m=ref(arg(n,2),d,op[n]=="Std.ReflOrd"?"cmpOrd":"cmpFn")
    if(orderCarrier[m]!=ref(arg(n,1),d,"T") || orderRefl[m])reject("comparator-instance")
    x="self" (d+1)
    premise(quant("forall","@Z",x,bin(orderAt(m,x,x),"==",zero)))
    orderRefl[m]=1
    return "reflCmp"
}
function orderConclusion(n,d,top,    v,t,m,l,s){
    if(!top)reject("nested-comparator")
    v=arg(n,1);check(v,"Vector");t=arg(n,2)
    requireOp(t,op[n]=="Std.ReflOrd"?"Vector.instOrd":"Vector.compareLex")
    m=ref(arg(t,3),d,op[n]=="Std.ReflOrd"?"cmpOrd":"cmpFn")
    l=natural(arg(v,2),d)
    if(!orderRefl[m] || orderCarrier[m]!=ref(arg(v,1),d,"T") ||
       !identicalTerm(arg(t,1),arg(v,1)) || natural(arg(t,2),d)!=l)reject("comparator-instance")
    parameter("@Seq<@Z>","input")
    premise(bin("size(input)","==",l))
    s=make(l,"at(input, ~)")
    return bin(compareLexValue(m,s,s,d),"==",zero)
}
function orderValue(n,d,    f,t,m,c,a,b){
    f=op[n];t=arg(n,1)
    if(f=="Ord.compare"){
        if(op[t]!~/^(Vector|Array|List)$/)reject("order-type")
        c=arg(n,2);requireOp(c,op[t] ".instOrd")
        m=ref(last(c,0),d,"cmpOrd")
        if(!identicalTerm(arg(c,1),arg(t,1)))reject("order-type")
        t=arg(t,1)
    }else if(f~/^(Vector|Array|List)\.compareLex$/)m=ref(last(n,2),d,"cmpFn")
    else reject("order-comparison")
    if(ref(t,d,"T")!=orderCarrier[m])reject("order-carrier")
    a=sequence(last(n,1),d);b=sequence(last(n,0),d)
    return compareLexValue(m,a,b,d)
}
function compareLexValue(m,a,b,d,    v,i){
    if(len[a]!=len[b])reject("compare-length")
    v=make(len[a],orderAt(m,body[a],body[b]))
    i=first(v,bin(body[v],"!=",zero),d)
    return cond(bin(i,"<",len[v]),readAt(v,i),zero)
}

# A partial equivalence relation need not be reflexive. Symmetry and
# transitivity are hypotheses of the supplied instance.
function relationInstance(n,d,    m,x,y,z,s,t){
    ref(arg(n,1),d,"T");m=comparison(arg(n,2),d)
    if(m=="" || (m in partialEq) || (m in reflexive))reject("overlapping-comparisons")
    if(op[n]=="ReflBEq"){
        reflexive[m]=1
        return "refl"
    }
    partialEq[m]=1
    x="first" ++fresh;y="second" fresh;z="third" fresh
    s=bin(related(m,x,y),"==>",related(m,y,x))
    t=bin(bin(related(m,x,y),"&&",related(m,y,z)),"==>",related(m,x,z))
    premise(quant("forall","@Z",x,quant("forall","@Z",y,bin(s,"&&",quant("forall","@Z",z,t)))))
    return "partialEq"
}
function sequenceBEq(n,d,    inst,m,s,t,i,p){
    inst=arg(n,2);requireOp(inst,op[arg(n,1)] ".instBEq")
    m=comparison(last(inst,0),d)
    s=sequence(arg(n,3),d);t=sequence(arg(n,4),d);i="pos" ++fresh
    p=compareAt(m,readAt(s,i),readAt(t,i))
    p=quant("forall","@N",i,bin(bin(i,"<",len[s]),"==>",p))
    return len[s]==len[t]?p:bin(bin(len[s],"==",len[t]),"&&",p)
}
function relationAt(n,d,x,y,    v,t,i){
    if(op[n]=="var")return related(ref(n,d,"rel"),x,y)
    check(n,"lambda");v=arg(n,2);check(v,"lambda");t=arg(v,2)
    if(op[t]=="Decidable.decide"){
        i=arg(t,2);t=arg(t,1)
        if(op[t]=="Eq")ref(arg(i,0),d+2,"D")
        else{
            check(t,"LT.lt");ref(arg(t,2),d+2,"LT");ref(arg(i,0),d+2,"decLT")
        }
    }else check(t,"BEq.beq")
    if(token[last(t,1)]!="v:1" || token[last(t,0)]!="v:0")reject("relation-operands")
    if(op[t]=="BEq.beq")return compareAt(comparison(arg(t,2),d+2),x,y)
    return bin(x,op[t]=="Eq"?"==":"<",y)
}
function aligned(a,b,    j){
    if(a==b)return
    for(j=1;j<=outerDepth;j++)
        if(role[j]=="n" && (bin(a,"==","n" j) in facts) && (bin(b,"==","n" j) in facts))return
    reject("lex-length")
}
function lexBool(n,d,    m,s,t,i,j,p,q){
    m=comparison(last(n,3),d)
    s=sequence(last(n,2),d);t=sequence(last(n,1),d)
    aligned(len[s],len[t])
    i="lex" ++fresh;j="pre" fresh
    p=compareAt(m,readAt(s,j),readAt(t,j))
    p=quant("forall","@N",j,bin(bin(j,"<",i),"==>",p))
    q=relationAt(last(n,0),d,readAt(s,i),readAt(t,i))
    return quant("exists","@N",i,bin(bin(i,"<",len[s]),"&&",bin(p,"&&",q)))
}
function proofOption(n,d,k,    a,f,t){
    if(op[n]=="Option.pmap"){
        a=option(arg(n,5),d);f=arg(n,4)
        if(op[f]=="Subtype.mk" && ar[f]==2)val[k]=val[a]
        else val[k]=mapValue(ref(f,d,"pf"),val[a],val[a])
    }else{
        a=option(arg(n,3),d);f=arg(n,4)
        check(f,"lambda");t=arg(f,2);check(t,"lambda")
        t=arg(t,2);check(t,"Option.some");t=arg(t,2);check(t,"Subtype.mk")
        if(token[arg(t,3)]!="v:1")reject("pbind-value")
        val[k]=val[a]
    }
    has[k]=has[a]
    return k
}
# The pinned matcher destructures one subtype value into its payload
# and a proof. A different argument or motive cannot silently select
# the last local value from a surrounding lambda.
function unpack(n,d,isBool,    i,f,t){
    i=last(n,1);f=last(n,0);check(f,"lambda")
    t=arg(f,2);check(t,"lambda")
    if(token[i]!="v:0" || role[d]!="local")reject("subtype-scrutinee")
    role[d+1]="local";localValue[d+1]=localValue[d];role[d+2]="proof"
    return isBool?boolean(arg(t,2),d+2):element(arg(t,2),d+2)
}
# Function equality over vectors quantifies exactly the input length.
# A top-level law may expose the argument as a parameter. Under an
# equivalence it must stay within its own universal quantifier.
function pointwise(t,a,b,d,top,    v,s,l,p,x,y,i,c){
    v=arg(t,1);s="input" ++fresh
    if(op[v]=="var" && op[arg(t,2)]=="var"){
        ref(v,d,"T");ref(arg(t,2),d+1,"T")
        return quant("forall","@Z",s,bin(app(a,d,s),"==",app(b,d,s)))
    }
    check(v,"Vector");ref(arg(v,1),d,"T");l=natural(arg(v,2),d)
    p=bin("size(" s ")","==",l)
    if(op[a]=="Vector.countP" || op[a]=="Vector.count"){
        if(!top || d!=outerDepth)reject("nested-count")
        check(arg(t,2),"Nat");parameter("@Seq<@Z>",s);premise(p)
        i="at(" s ", j)"
        if(op[a]=="Vector.countP")x=testAt(last(a,0),d,i)
        else x=compareAt(comparison(last(a,1),d),i,element(last(a,0),d))
        x=counted(l,x)
        if(op[b]=="Vector.countP")y=counted(l,testAt(last(b,0),d,i))
        else{
            check(b,"lambda");role[d+1]="s";lengthAt[d+1]=l
            if(op[arg(b,2)]!="OfNat.ofNat" && token[arg(b,2)]!~/^v:[1-9]/)reject("count-result")
            y=natural(arg(b,2),d+1)
        }
        return bin(x,"==",y)
    }
    check(a,"Vector.map");check(arg(t,2),"Vector")
    i="at(" s ", ~)";x=make(l,app(arg(a,4),d,i))
    if(op[b]=="id")y=make(l,i)
    else if(op[b]=="Vector.map")y=make(l,app(arg(b,4),d,i))
    else{
        check(b,"lambda");c=arg(b,2);check(c,"Vector.replicate")
        role[d+1]="s";lengthAt[d+1]=l
        y=make(natural(arg(c,2),d+1),ref(arg(c,3),d+1,"e"))
    }
    if(top){parameter("@Seq<@Z>",s);premise(p);return same(x,y,1)}
    return quant("forall","@Seq<@Z>",s,bin(p,"==>",same(x,y,0)))
}
