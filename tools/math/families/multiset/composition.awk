# Disjoint sums have two independent count functions. The same payload
# injected on opposite sides never collides, even for equal source types.
function tagCount(n,d,k,right,    f,i){
    f=op[n]
    if(f=="Multiset.disjSum"){
        ref(arg(n,1),d,"T");ref(arg(n,2),d,"T")
        return countAt(arg(n,right?4:3),d,k)
    }
    if(f=="Multiset.map"){
        check(arg(n,2),"Sum");i=arg(n,3)
        if(op[i]!~/^Sum\.in[lr]$/ || ar[i]!=2)reject("tag-map")
        ref(arg(i,1),d,"T");ref(arg(i,2),d,"T")
        return right==(op[i]=="Sum.inr")?countAt(arg(n,4),d,k):zero
    }
    if(f=="HAdd.hAdd"){
        joinInstance(n)
        return bin(tagCount(arg(n,5),d,k,right),"+",tagCount(arg(n,6),d,k,right))
    }
    unsupported(n)
}
function tagRelation(a,b,c,e,strict,    le,ge){
    le=bin(a,"<=",b);ge=bin(b,"<=",a)
    if(c!=""){
        le=bin(le,"&&",bin(c,"<=",e))
        ge=bin(ge,"&&",bin(e,"<=",c))
    }
    le=quant("forall","@Z","item",le)
    if(!strict)return le
    return bin(le,"&&",neg(quant("forall","@Z","item",ge)))
}
function tagType(n,d){
    check(n,"Sum")
    return ref(arg(n,1),d,"T") ":" ref(arg(n,2),d,"T")
}
function taggedMono(n,d,    f,i,t,a,b,c,r,s,p,src,dst,u,v){
    check(arg(n,1),"Multiset");check(arg(n,2),"Multiset")
    src=ref(arg(arg(n,1),1),d,"T")
    dst=tagType(arg(arg(n,2),1),d)
    for(i=3;i<=4;i++){
        t=arg(n,i);requireOp(t,"PartialOrder.toPreorder")
        u=arg(t,1);check(u,"Multiset");u=arg(u,1)
        v=arg(t,2);requireOp(v,"Multiset.instPartialOrder");v=arg(v,1)
        if(i==3){
            if(ref(u,d,"T")!=src || ref(v,d,"T")!=src)reject("tag-order-source")
        }else if(tagType(u,d)!=dst || tagType(v,d)!=dst)reject("tag-order-target")
    }
    if(d!=outerDepth || withCard)reject("nested-sum-order")
    f=arg(n,5)
    r=op[f]!="lambda"
    if(!r){
        check(arg(f,1),"Multiset")
        if(ref(arg(arg(f,1),1),d,"T")!=src)reject("tag-section-source")
        t=arg(f,2);check(t,"Multiset.disjSum")
        if(token[arg(t,3)]!="v:0" || token[arg(t,4)]=="v:0")reject("tag-section")
        c=countAt(arg(t,4),d+1,"item")
    }else{
        check(f,"Multiset.disjSum");if(ar[f]!=3)reject("tag-section")
        t=f
        c=countAt(arg(f,3),d,"item")
    }
    u=ref(arg(t,1),d+!r,"T");v=ref(arg(t,2),d+!r,"T")
    if((u ":" v)!=dst || (r?v:u)!=src)reject("tag-section-type")
    parameter(sortOf["m"],"smaller");parameter(sortOf["m"],"larger")
    a=mapValue("smaller","item",zero);b=mapValue("larger","item",zero)
    s=op[n]=="StrictMono"
    p=r?tagRelation(c,c,a,b,s):tagRelation(a,b,c,c,s)
    return bin(tagRelation(a,b,"","",s),"==>",p)
}
function taggedProp(n,d,top,    f,t,k,a,b,l,r,x,y,i,j,p,q,rel){
    f=op[n]
    if(f=="Monotone" || f=="StrictMono"){
        if(!top)reject("nested-sum-order")
        return taggedMono(n,d)
    }
    if(f=="Membership.mem" && op[arg(n,1)]=="Sum"){
        requireOp(arg(n,3),"Multiset.instMembership");check(arg(n,2),"Multiset")
        t=arg(n,5);a=arg(n,4)
        if(op[t]=="Sum.inl" || op[t]=="Sum.inr")
            return positive(tagCount(a,d,element(arg(t,3),d),op[t]=="Sum.inr"))
        k=ref(t,d,"tagged")
        return positive(cond("isRight" slot(t,d),tagCount(a,d,k,1),tagCount(a,d,k,0)))
    }
    if(f=="Eq" && op[arg(n,1)]=="Sum"){
        i=arg(n,2);j=arg(n,3)
        if(op[i]!~/^Sum\.in[lr]$/)reject("tag-equality")
        k=ref(j,d,"tagged");p="isRight" slot(j,d)
        return bin(op[i]=="Sum.inr"?p:neg(p),"&&",bin(element(arg(i,3),d),"==",k))
    }
    if(f=="Multiset.Nodup" && op[arg(n,1)]=="Sum"){
        t=arg(n,2);k="key" ++fresh
        return every(k,bin(bin(tagCount(t,d,k,0),"<=",one),"&&",bin(tagCount(t,d,k,1),"<=",one)),top)
    }
    if(f!~/^(Eq|LE\.le|LT\.lt)$/ || op[arg(n,1)]!="Multiset" || op[arg(arg(n,1),1)]!="Sum")return ""
    if(f!="Eq"){
        i=arg(n,2);requireOp(i,f=="LE.le"?"Preorder.toLE":"Preorder.toLT")
        i=arg(i,2);requireOp(i,"PartialOrder.toPreorder");requireOp(arg(i,2),"Multiset.instPartialOrder")
    }
    k="key" ++fresh;a=last(n,1);b=last(n,0)
    l=tagCount(a,d,k,0);r=tagCount(a,d,k,1)
    x=tagCount(b,d,k,0);y=tagCount(b,d,k,1)
    rel=f=="Eq"?"==":"<="
    p=bin(bin(l,rel,x),"&&",bin(r,rel,y))
    if(f!="LT.lt")return every(k,p,top)
    q=bin(bin(x,"<=",l),"&&",bin(y,"<=",r))
    return bin(every(k,p,0),"&&",neg(every(k,q,0)))
}

# Product multiplicities count all choices of one occurrence on each side.
function natPair(n){
    check(n,"Prod");check(arg(n,1),"Nat");check(arg(n,2),"Nat")
}
function diagonalStep(n){
    if(op[n]=="Nat.succ" && !ar[n])return 1
    check(n,"id");check(arg(n,1),"Nat")
    if(ar[n]!=1)reject("diagonal-function")
    return 0
}
# The three coordinate shifts are injective. A predecessor only contributes
# when each shifted coordinate is positive. Swapping reverses the lookup.
function diagonalCount(n,d,x,y,    f,t,p,q,i,j,a,b,g){
    f=op[n]
    if(f=="Multiset.ofList"){
        natPair(arg(n,1));n=arg(n,2);check(n,"List.Nat.antidiagonal")
    }else if(f=="Multiset.cons" || f=="Singleton.singleton"){
        natPair(arg(n,1))
        if(f=="Singleton.singleton"){
            check(arg(n,2),"Multiset");natPair(arg(arg(n,2),1))
            requireOp(arg(n,3),"Multiset.instSingleton");natPair(arg(arg(n,3),1))
            p=arg(n,4)
        }else p=arg(n,2)
        a=bin(x,"==",coordinate(p,d,0));b=bin(y,"==",coordinate(p,d,1))
        t=cond(bin(a,"&&",b),one,zero)
        return f=="Multiset.cons"?bin(diagonalCount(arg(n,3),d,x,y),"+",t):t
    }else if(f=="Multiset.map"){
        natPair(arg(n,1));natPair(arg(n,2));p=arg(n,3);q=arg(n,4)
        if(op[p]=="Prod.swap"){
            check(arg(p,1),"Nat");check(arg(p,2),"Nat")
            return diagonalCount(q,d,y,x)
        }
        check(p,"Prod.map")
        for(i=1;i<=4;i++)check(arg(p,i),"Nat")
        i=diagonalStep(arg(p,5));j=diagonalStep(arg(p,6))
        if(!i && !j)reject("diagonal-function")
        g=i && j?bin(positive(x),"&&",positive(y)):(i?positive(x):positive(y))
        return cond(g,diagonalCount(q,d,i?minus(x,one):x,j?minus(y,one):y),zero)
    }else check(n,"Multiset.Nat.antidiagonal")
    return cond(bin(bin(x,"+",y),"==",natural(arg(n,1),d)),one,zero)
}
function coordinate(n,d,right,    pair){
    if(diagonal && op[n]=="Prod.mk"){
        check(arg(n,1),"Nat");check(arg(n,2),"Nat")
        return natural(arg(n,right?4:3),d)
    }
    if(op[n]=="Prod.mk")return element(arg(n,right?4:3),d)
    pair=ref(n,d,"tuple")
    return right?"snd" slot(n,d):pair
}
function pairCount(n,d,x,y,    f,i,a,b,z,t){
    if(diagonal)return diagonalCount(n,d,x,y)
    f=op[n]
    if(f=="SProd.sprod" || f=="Multiset.product"){
        if(f=="SProd.sprod"){
            i=arg(n,4)
            if(op[i]=="List.instSProd"){
                a=imageCount(arg(n,5),d,x,"~")
                b=imageCount(arg(n,6),d,y,"~")
                return bin(a,"*",b)
            }
            requireOp(i,"Multiset.instSProd")
        }
        return bin(countAt(last(n,1),d,x),"*",countAt(last(n,0),d,y))
    }
    if(f=="Multiset.ofList")return pairCount(arg(n,2),d,x,y)
    if(f=="HAdd.hAdd"){
        joinInstance(n)
        return bin(pairCount(arg(n,5),d,x,y),"+",pairCount(arg(n,6),d,x,y))
    }
    if(f=="OfNat.ofNat")return countAt(n,d,x)
    if(f=="Singleton.singleton"){
        requireOp(arg(n,3),"Multiset.instSingleton");t=arg(n,4)
        a=bin(x,"==",coordinate(t,d,0));b=bin(y,"==",coordinate(t,d,1))
        return cond(bin(a,"&&",b),one,zero)
    }
    check(n,"Multiset.map");i=arg(n,3)
    if(op[i]=="Prod.mk" && ar[i]==3)
        return cond(bin(x,"==",element(arg(i,3),d)),countAt(arg(n,4),d,y),zero)
    check(i,"lambda");ref(arg(i,1),d,"T")
    z=arg(i,2);check(z,"Prod.mk")
    if(token[arg(z,3)]!="v:0")reject("pair-map")
    role[d+1]="local"
    if(token[arg(z,4)]=="v:0")reject("pair-map")
    b=element(arg(z,4),d+1)
    return cond(bin(y,"==",b),countAt(arg(n,4),d,x),zero)
}
function productProp(n,d,top,    x,y,a,b,p){
    if(diagonal)natPair(op[n]=="Multiset.Nodup"?arg(n,1):arg(arg(n,1),1))
    x="first" ++fresh;y="second" fresh
    a=pairCount(arg(n,2),d,x,y)
    if(op[n]=="Multiset.Nodup")p=bin(a,"<=",one)
    else p=bin(a,"==",pairCount(arg(n,3),d,x,y))
    return every(x,every(y,p,top),top)
}

# Finite families of histograms default to the empty bag. A missing
# entry inside a histogram has multiplicity zero.
function mappedCount(n,d,x,k,    m){
    m=ref(n,d,"kernelMap")
    return cond("contains(" m ", " x ")",mapValue("at(" m ", " x ")",k,zero),zero)
}
function contribution(n,d,x,k){
    if(op[n]=="var")return mappedCount(n,d,x,k)
    check(n,"lambda");ref(arg(n,1),d,"T")
    localElement[d+1]=x;role[d+1]="local"
    return countAt(arg(n,2),d+1,k)
}
# For every key compute the sum of the contributions of all source
# occurrences. The target key and prefix stay local to the observation.
function histogram(s,k,w,    id,m,c,v,p,t){
    id=s "|" w
    if(!(id in weighted)){
        m="hist" ++fresh;c="total" fresh;v="point" fresh
        weighted[id]=m
        gsub(/TARGET/,v,w)
        p=bin("size(" c ")","==",bin("size(" s ")","+",one))
        p=bin(p,"&&",bin("at(" c ", " zero ")","==",zero))
        t=bin("at(" c ", (j + " one "))","==",bin("at(" c ", j)","+",w))
        p=bin(p,"&&",quant("forall","@N","j",bin(bin("j","<","size(" s ")"),"==>",t)))
        p=bin(p,"&&",bin("at(" c ", size(" s "))","==",mapValue(m,v,zero)))
        parameter("@Map<@Z,@N>",m)
        premise(quant("forall","@Z",v,quant("exists","@Seq<@N>",c,p)))
    }
    return mapValue(weighted[id],k,zero)
}
function bindCount(n,g,d,k,h,    f,s,x,y){
    if(d!=outerDepth)reject("nested-bind")
    f=op[n]
    if(f=="Multiset.map")
        return bindCount(arg(n,4),g,d,k,plug(h,transform(arg(n,3),d,"~")))
    if(f=="HAdd.hAdd"){
        joinInstance(n)
        return bin(bindCount(arg(n,5),g,d,k,h),"+",bindCount(arg(n,6),g,d,k,h))
    }
    if(f=="Multiset.cons" || f=="Singleton.singleton"){
        if(f=="Singleton.singleton")requireOp(arg(n,3),"Multiset.instSingleton")
        x=element(arg(n,f=="Multiset.cons"?2:4),d)
        y=contribution(g,d,plug(h,x),k)
        return f=="Multiset.cons"?bin(y,"+",bindCount(arg(n,3),g,d,k,h)):y
    }
    if(f=="OfNat.ofNat"){
        contribution(g,d,"unused",k)
        return countAt(n,d,k)
    }
    check(n,"var");s=ref(n,d,"m")
    x=plug(h,"at(" s ", j)")
    y=contribution(g,d,x,"TARGET")
    return histogram(s,k,y)
}
function joinedCount(n,d,k,    f,s,x){
    if(d!=outerDepth)reject("nested-join")
    f=op[n]
    if(f=="Multiset.map")return bindCount(arg(n,4),arg(n,3),d,k,"~")
    if(f=="OfNat.ofNat")return countAt(n,d,k)
    if(f=="Singleton.singleton"){
        requireOp(arg(n,3),"Multiset.instSingleton")
        return countAt(arg(n,4),d,k)
    }
    if(f=="Multiset.cons")return bin(countAt(arg(n,2),d,k),"+",joinedCount(arg(n,3),d,k))
    if(f=="HAdd.hAdd"){
        joinInstance(n)
        return bin(joinedCount(arg(n,5),d,k),"+",joinedCount(arg(n,6),d,k))
    }
    s=ref(n,d,"bags");x=mapValue("at(" s ", j)","TARGET",zero)
    return histogram(s,k,x)
}
