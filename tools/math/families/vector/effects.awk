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
    if(effectFolds && op[b]=="pi" && op[arg(b,2)]=="var" && ar[arg(b,2)]==1){
        t=arg(b,2)
        if(slot(arg(t,0),d+2)!=effectType)return ""
        if(d!=outerDepth)reject("nested-effect-function")
        ref(arg(t,0),d+2,"effect");ref(arg(t,1),d+2,"T")
        carrier(a,d);carrier(arg(b,1),d+1)
        return "transition"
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
    if(effectFolds){
        ref(t,d,"T")
        a=foldValue(arg(n,2),d,0);b=foldValue(arg(n,3),d,0)
        return sameOption(a,b)
    }
    if(op[t]=="Option")ref(arg(t,1),d,"T")
    else check(t,"Bool")
    a=effectValue(arg(n,2),d,op[t]);b=effectValue(arg(n,3),d,op[t])
    p=okEffect[a];q=okEffect[b]
    t=op[t]=="Option"?sameOption(a,b):iff(val[a],val[b])
    if(p=="true" && q=="true")return t
    return bin(iff(p,q),"&&",bin(bin(p,"&&",q),"==>",t))
}
# A finite map represents the values of an Option computation at each
# prefix. Missing intermediate states propagate failure through bind.
function transitionAt(k,f,d,x,y,    v,t,u,h){
    if(op[f]=="lambda"){
        v=arg(f,2);check(v,"lambda")
        carrier(arg(f,1),d);carrier(arg(v,1),d+1)
        role[d+1]=role[d+2]="local";localValue[d+1]=x;localValue[d+2]=y
        t=arg(v,2);d+=2
        if(op[t]=="Pure.pure"){
            effectAdapter(t,d,1);ref(arg(t,3),d,"T")
            has[k]="true";val[k]=element(arg(t,4),d);return
        }
        if(op[t]=="Vector.foldlM_attachWith.match_1"){
            if(token[last(t,1)]!="v:0")reject("subtype-scrutinee")
            t=last(t,0);check(t,"lambda");t=arg(t,2);check(t,"lambda")
            check(arg(t,1),"Membership.mem")
            role[d+1]="local";localValue[d+1]=y;role[d+2]="proof";d+=2
            t=arg(t,2)
        }
        if(op[t]!="var" || ar[t]!=2)reject("transition-function")
        for(v=1;v<=2;v++){
            u=arg(t,v)
            if(op[u]=="Subtype.mk"){
                h=arg(u,4)
                if(op[h]!="var" || ar[h]!=2 || !identicalTerm(arg(u,3),arg(h,1)))reject("transition-proof")
                ref(arg(h,0),d,"proof")
                if(op[arg(h,2)]=="Subtype.property"){
                    check(arg(u,3),"Subtype.val")
                    if(!identicalTerm(arg(arg(u,3),3),arg(arg(h,2),3)))reject("transition-proof")
                }else ref(arg(h,2),d,"proof")
            }
        }
        x=element(arg(t,1),d);y=element(arg(t,2),d);f=arg(t,0)
    }
    v=ref(f,d,"transition")
    t="at(" v ", " x ")"
    has[k]=bin("contains(" v ", " x ")","&&","contains(" t ", " y ")")
    val[k]="at(" t ", " y ")"
}
function stateAt(s,j,p,x,    h,y){
    h="contains(" s ", " j ")"
    y=bin(h,"&&",bin("at(" s ", " j ")","==",x))
    return p=="true"?y:cond(p,y,neg(h))
}
function foldValue(n,d,prior,    f,k,b,t,a,s,r,l,c,x,z,p,h){
    f=op[n];k=++fresh
    if(d!=outerDepth+(prior?1:0))reject("nested-effect-fold")
    if(f=="Bind.bind" && !prior){
        ref(arg(n,1),d,"effect")
        b=arg(n,2);requireOp(b,"Monad.toBind")
        ref(arg(b,1),d,"effect");ref(arg(b,2),d,"monad")
        t=ref(arg(n,4),d,"T")
        b=arg(n,6);check(b,"lambda")
        if(ref(arg(n,3),d,"T")!=t || ref(arg(b,1),d,"T")!=t)reject("bind-type")
        a=foldValue(arg(n,5),d,0)
        role[d+1]="local";localValue[d+1]=val[a]
        return foldValue(arg(b,2),d+1,a)
    }
    if(f=="var" && ar[n]==2){
        transitionAt(k,arg(n,0),d,element(arg(n,1),d),element(arg(n,2),d))
        if(prior)has[k]=bin(has[prior],"&&",has[k])
        return k
    }
    if(f=="Pure.pure" && !prior){
        effectAdapter(n,d,1);ref(arg(n,3),d,"T")
        has[k]="true";val[k]=element(arg(n,4),d)
        return k
    }
    if(f!~/^(Array|Vector)\.fold[lr]M$/)reject("fold-effect")
    r=f~/foldrM$/;a=f~/^Vector/?6:5
    ref(arg(n,a==6?1:3),d,"effect");ref(arg(n,a-1),d,"monad")
    s=sequence(arg(n,a+2),d);l=len[s]
    if(a==6){
        if(natural(arg(n,4),d)!=l)reject("fold-length")
    }else if(natural(arg(n,r?9:8),d)!=zero || natural(arg(n,r?8:9),d)!=l)reject("array-range")
    if(prior && token[arg(n,a+1)]!="v:0")reject("bind-accumulator")
    z=element(arg(n,a+1),d)
    c="state" k;parameter("@Map<@N,@Z>",c)
    premise(stateAt(c,zero,prior?has[prior]:"true",z))
    x=readAt(s,r?bin(l,"-",bin("j","+",one)):"j")
    z="at(" c ", j)"
    transitionAt(k,arg(n,a),d,r?x:z,r?z:x)
    p="contains(" c ", j)"
    if(has[k]!="true")p=bin(p,"&&",has[k])
    h=stateAt(c,bin("j","+",one),p,val[k])
    premise(quant("forall","@N","j",bin(bin("j","<",l),"==>",h)))
    has[k]="contains(" c ", " l ")";val[k]="at(" c ", " l ")"
    return k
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
