# Specialize the quantified type constructor to Option. The error set
# records outer none independently of the payload (including inner none).
function effectBinder(n,d,    a,b,t,u){
    a=arg(n,1);b=arg(n,2)
    if(op[a]=="sort" && op[b]=="sort"){
        if(d!=outerDepth || effectType || token[a]!~/^u:(1|[A-Za-z0-9_]+\+1)$/ ||
           token[b]!~/^u:(1|[A-Za-z0-9_]+\+1)$/)reject("effect-kind")
        effectType=d+1
        return "effect"
    }
    if(op[b]!="var" || ar[b]!=1 || token[a]!~/^v:/)return ""
    t=arg(b,0)
    if(slot(t,d+1)!=effectType)return ""
    if(d!=outerDepth)reject("nested-effect-function")
    ref(t,d+1,"effect");ref(a,d,"T")
    parameter("@Set<@Z>","failed" (d+1))
    u=arg(b,1)
    if(op[u]=="Bool")return "truth"
    check(u,"Option");ref(arg(u,1),d+1,"T")
    return "result"
}
function effectClass(n,d){
    ref(arg(n,1),d,"effect")
    if(op[n]=="Monad"){
        if(effectInstance)reject("multiple-monads")
        effectInstance=d+1;return "monad"
    }
    ref(arg(n,2),d,"monad");return "lawfulMonad"
}
function effectAdapter(n,d,pure,    i,b){
    ref(arg(n,1),d,"effect")
    i=arg(n,2)
    requireOp(i,pure?"Applicative.toPure":"Applicative.toFunctor")
    ref(arg(i,1),d,"effect")
    i=arg(i,2);requireOp(i,"Monad.toApplicative")
    ref(arg(i,1),d,"effect");ref(arg(i,2),d,"monad")
    if(!pure){
        check(arg(n,3),"Bool");check(arg(n,4),"Bool")
        b=arg(n,5);check(b,"lambda");b=arg(b,2);check(b,"Bool.not")
        if(token[arg(b,1)]!="v:0")reject("effect-negation")
    }
}
function effectEq(n,d,    typ,a,b,t,p,q){
    typ=arg(n,1);ref(arg(typ,0),d,"effect");t=arg(typ,1)
    if(op[t]=="Option")ref(arg(t,1),d,"T")
    else check(t,"Bool")
    a=effectValue(arg(n,2),d,op[t]);b=effectValue(arg(n,3),d,op[t])
    p=okEffect[a];q=okEffect[b]
    t=op[t]=="Option"?sameOption(a,b):iff(val[a],val[b])
    if(p=="true" && q=="true")return t
    return bin(iff(p,q),"&&",bin(bin(p,"&&",q),"->",t))
}
function effectValue(n,d,t,    k,f,a,b,s,i,p,m,h,v,j,z,all,some,pure,flip,start,stop){
    k=++fresh;f=op[n]
    if(f=="var" && ar[n]==1 && t=="Bool"){
        m=arg(n,0);v=element(arg(n,1),d)
        okEffect[k]=neg("contains(failed" slot(m,d) ", " v ")")
        val[k]="contains(" ref(m,d,"truth") ", " v ")"
        return k
    }
    if(f=="Pure.pure"){
        effectAdapter(n,d,1);okEffect[k]="true"
        if(t=="Bool")val[k]=boolean(arg(n,4),d)
        else{a=option(arg(n,4),d);val[k]=val[a];has[k]=has[a]}
        return k
    }
    if(f=="Functor.map" && t=="Bool"){
        effectAdapter(n,d,0)
        a=effectValue(arg(n,6),d,t);okEffect[k]=okEffect[a];val[k]=neg(val[a])
        return k
    }
    if(f!~/^(Vector|Array|List)\.(allM|anyM|find(Some)?(Rev)?M[?])$/)unsupported(n)
    if((t=="Option")!=(f~/find/))reject("effect-result")
    a=f~/^Array\.(allM|anyM)$/?2:0
    s=sequence(last(n,a),d);p=last(n,a+1)
    if(a && (natural(last(n,1),d)!=zero || natural(last(n,0),d)!=len[s]))reject("array-range")
    if(f~/^List\./){
        ref(arg(n,1),d,"effect");ref(arg(n,2),d,"monad")
    }else{
        ref(last(n,a+2),d,"monad")
        b=f~/^Vector\./?(f~/\.find(Rev)?M[?]$/?3:1):(f~/findSome/?3:(f=="Array.findM?"?1:2))
        ref(arg(n,b),d,"effect")
    }
    # first constrains all reads to indices strictly below the length.
    # The successful payload read uses that same guard in sameOption.
    if(f~/Rev/)s=make(len[s],readAt(s,bin(len[s],"-",bin("~","+",one))))
    some=f~/findSome/;all=f~/allM$/
    if(op[p]=="lambda"){
        ref(arg(p,1),d,"T");b=arg(p,2)
        pure=op[b]=="Pure.pure";flip=op[b]=="Functor.map"
        if(!pure && !flip)reject("effect-callback")
        effectAdapter(b,d+1,pure)
        j=last(b,0)
        if(op[j]!="var" || ar[j]!=1 || token[arg(j,1)]!="v:0")reject("effect-argument")
        p=arg(j,0);m=slot(p,d+1)
        h=ref(p,d+1,pure?(some?"partial":"p"):(some?"result":"truth"))
    }else{
        m=slot(p,d);h=ref(p,d,some?"result":"truth")
    }
    v=body[s];z="contains(" h ", " v ")"
    if(all!=flip)z=neg(z)
    if(!pure)z=bin("contains(failed" m ", " v ")","||",z)
    i=first(s,z,d)
    start=bin(i,"<",len[s]);stop=readAt(s,i)
    okEffect[k]=pure?"true":neg(bin(start,"&&","contains(failed" m ", " stop ")"))
    if(t=="Bool")val[k]=all?neg(start):start
    else{
        has[k]=start
        val[k]=some?"at(" h ", " stop ")":stop
    }
    return k
}
