# Product multiplicities count all choices of one occurrence on each side.
function coordinate(n,d,right,    pair){
    if(op[n]=="Prod.mk")return element(arg(n,right?4:3),d)
    pair=ref(n,d,"tuple")
    return right?"snd" slot(n,d):pair
}
function pairCount(n,d,x,y,    f,i,a,b,z,t){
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
        p=bin(p,"&&",quant("forall","@N","j",bin(bin("j","<","size(" s ")"),"->",t)))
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
