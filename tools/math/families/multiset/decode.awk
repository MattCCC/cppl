# A multiset is observed only through counts. Missing keys and zero counts
# are indistinguishable. In particular never compare the underlying maps.
BEGIN {
    sortOf["m"]="@Map<@Z,@N>";sortOf["e"]="@Z";sortOf["n"]="@N"
    sortOf["p"]="@Set<@Z>"
}
function resetFamily(){
    fresh=0
    withCard=($6~/(^|,)Multiset\.(card|countP)(,|$)/)
    delete sums
}
function instance(n,d){
    if(op[n]=="DecidableEq"){ref(arg(n,1),d,"T");return "D"}
    if(op[n]=="DecidablePred"){ref(arg(n,2),d,"p");return "P"}
    unsupported(n)
}
function binder(n,d){
    constraint=""
    if(op[n]=="Multiset"){
        ref(arg(n,1),d,"T")
        if(withCard){
            parameter("@Seq<@Z>","items" (d+1))
            constraint=enumeration(d+1)
        }
        return "m"
    }
    if(op[n]=="Nat")return "n"
    if(token[n]~/^v:/ && role[slot(n,d)]=="T")return "e"
    # Predicate specialization to finite support is only valid for a
    # universally quantified parameter, never a nested existential.
    if(op[n]=="pi" && token[arg(n,2)]=="u:0" && token[arg(n,1)]~/^v:/){
        ref(arg(n,1),d,"T");return "p"
    }
    return ""
}
function element(n,d){return ref(n,d,"e")}
function predicate(n,d,x){return "contains(" ref(n,d,"p") ", " x ")"}
function positive(x){return bin(zero,"<",x)}
# All enumerations of a finite bag have the same size and predicate
# totals. Constrain every count, including zero outside the support.
function prefix(seq,s,p,    bounds,step){
    bounds=bin(bin("size(" s ")","==",bin("size(" seq ")","+",one)),"&&",bin("at(" s ", " zero ")","==",zero))
    step=bin("at(" s ", (j + " one "))","==",bin("at(" s ", j)","+",cond(p,one,zero)))
    return bin(bounds,"&&",quant("forall","@N","j",bin(bin("j","<","size(" seq ")"),"->",step)))
}
function enumeration(i,    s,c,p){
    s="items" i;c="freq" i
    p=prefix(s,c,bin("at(" s ", j)","==","item"))
    p=bin(p,"&&",bin("at(" c ", size(" s "))","==",mapValue("m" i,"item",zero)))
    return quant("forall","@Z","item",quant("exists","@Seq<@N>",c,p))
}
function totalOf(n,d,p,    f,x,y,s,c,v,i){
    f=op[n]
    if(f=="var"){
        ref(n,d,"m");s="items" slot(n,d)
        if(!p)return "size(" s ")"
        c="subtotal" slot(n,d) p
        if(!sums[c]++){
            parameter("@Seq<@N>",c)
            premise(prefix(s,c,"contains(" p ", at(" s ", j))"))
        }
        return "at(" c ", size(" s "))"
    }
    if(f=="Multiset.filter" && !p){
        ref(arg(n,3),d,"P")
        return totalOf(arg(n,4),d,ref(arg(n,2),d,"p"))
    }
    if(f=="OfNat.ofNat")return countAt(n,d,"item")
    if(f=="Multiset.cons" || f=="Singleton.singleton" || f=="Multiset.replicate"){
        if(f=="Singleton.singleton")requireOp(arg(n,3),"Multiset.instSingleton")
        v=element(arg(n,f=="Multiset.cons"?2:ar[n]),d)
        x=f=="Multiset.replicate"?natural(arg(n,2),d):one
        if(p)x=cond("contains(" p ", " v ")",x,zero)
        return f=="Multiset.cons"?bin(totalOf(arg(n,3),d,p),"+",x):x
    }
    if(f=="Multiset.erase" && !p){
        ref(arg(n,2),d,"D")
        v=element(arg(n,4),d)
        x=totalOf(arg(n,3),d,p)
        return cond(positive(countAt(arg(n,3),d,v)),minus(x,one),x)
    }
    if(f=="HAdd.hAdd" || f=="HSMul.hSMul"){
        # Validate the same instance chain as the pointwise interpretation.
        countAt(n,d,"item")
        y=totalOf(arg(n,6),d,p)
        if(f=="HAdd.hAdd")return bin(totalOf(arg(n,5),d,p),"+",y)
        return bin(natural(arg(n,5),d),"*",y)
    }
    unsupported(n)
}
function otherNat(n,d){
    if(op[n]=="Multiset.card")return totalOf(arg(n,2),d,"")
    if(op[n]=="Multiset.countP"){
        ref(arg(n,3),d,"P")
        return totalOf(arg(n,4),d,ref(arg(n,2),d,"p"))
    }
    if(op[n]=="Nat.pred")return minus(natural(arg(n,1),d),one)
    if(op[n]=="Multiset.count"){
        ref(arg(n,2),d,"D")
        return countAt(arg(n,4),d,element(arg(n,3),d))
    }
    unsupported(n)
}
function countAt(n,d,k,    f,x,y,v,b,i){
    f=op[n]
    if(f=="var")return mapValue(ref(n,d,"m"),k,zero)
    if(f=="OfNat.ofNat"){
        check(arg(n,1),"Multiset")
        if(token[arg(n,2)]!="n:0")reject("numeral")
        requireOp(arg(n,3),"Zero.toOfNat0");requireOp(arg(arg(n,3),2),"Multiset.instZero")
        return zero
    }
    if(f=="Singleton.singleton"){
        requireOp(arg(n,3),"Multiset.instSingleton")
        return cond(bin(k,"==",element(arg(n,4),d)),one,zero)
    }
    if(f=="Multiset.replicate")
        return cond(bin(element(arg(n,3),d),"==",k),natural(arg(n,2),d),zero)
    if(f=="Multiset.cons")
        return bin(countAt(arg(n,3),d,k),"+",cond(bin(k,"==",element(arg(n,2),d)),one,zero))
    if(f=="Multiset.filter"){
        ref(arg(n,3),d,"P")
        return cond(predicate(arg(n,2),d,k),countAt(arg(n,4),d,k),zero)
    }
    if(f=="Multiset.dedup"){
        ref(arg(n,2),d,"D")
        return cond(positive(countAt(arg(n,3),d,k)),one,zero)
    }
    if(f=="Multiset.ndunion" || f=="Multiset.ndinter"){
        ref(arg(n,2),d,"D")
        x=countAt(arg(n,3),d,k);y=countAt(arg(n,4),d,k)
        return cond(positive(y),f=="Multiset.ndunion"?y:x,
                    f=="Multiset.ndunion"?cond(positive(x),one,zero):zero)
    }
    if(f=="Multiset.ndinsert" || f=="Multiset.erase"){
        ref(arg(n,2),d,"D")
        i=f=="Multiset.erase"?4:3
        b=bin(k,"==",element(arg(n,i),d));x=countAt(arg(n,7-i),d,k)
        if(i==4)return cond(b,minus(x,one),x)
        return cond(bin(b,"&&",bin(x,"==",zero)),one,x)
    }
    if(f=="HAdd.hAdd" || f=="HSub.hSub"){
        v=f=="HAdd.hAdd"?"Add":"Sub"
        requireOp(arg(n,4),"instH" v)
        i=arg(arg(n,4),2);requireOp(i,"Multiset.inst" v)
        if(v=="Sub")ref(arg(i,2),d,"D")
        x=countAt(arg(n,5),d,k);y=countAt(arg(n,6),d,k)
        return v=="Add"?bin(x,"+",y):minus(x,y)
    }
    if(f=="HSMul.hSMul"){
        i=arg(n,4);requireOp(i,"instHSMul")
        i=arg(i,3);requireOp(i,"AddMonoid.toNatSMul")
        i=arg(i,2);requireOp(i,"AddCommMonoid.toAddMonoid")
        i=arg(i,2);requireOp(i,"AddCancelCommMonoid.toAddCommMonoid")
        requireOp(arg(i,2),"Multiset.instAddCancelCommMonoid")
        return bin(natural(arg(n,5),d),"*",countAt(arg(n,6),d,k))
    }
    if(f=="Union.union" || f=="Inter.inter"){
        i=arg(n,2);requireOp(i,"Multiset.inst" substr(f,1,5));ref(arg(i,2),d,"D")
        return minmax(countAt(arg(n,3),d,k),countAt(arg(n,4),d,k),f=="Inter.inter"?"min":"max")
    }
    if(f=="ite")return cond(prop(arg(n,2),d,0),countAt(arg(n,4),d,k),countAt(arg(n,5),d,k))
    unsupported(n)
}
function every(k,x,top){
    if(top){parameter("@Z",k);return x}
    return quant("forall","@Z",k,x)
}
function otherProp(n,d,top,    f,x,y,i,k,b){
    f=op[n]
    if(f=="var" && ar[n]==1)return predicate(arg(n,0),d,element(arg(n,1),d))
    if(f=="Membership.mem"){
        requireOp(arg(n,3),"Multiset.instMembership")
        return positive(countAt(arg(n,4),d,element(arg(n,5),d)))
    }
    k="key" ++fresh
    if(f=="Multiset.Nodup")return every(k,bin(countAt(arg(n,2),d,k),"<=",one),top)
    if(f!~/^(Eq|Ne|LE\.le|LT\.lt|HasSubset\.Subset|Disjoint)$/)unsupported(n)
    check(arg(n,1),"Multiset")
    x=countAt(last(n,1),d,k);y=countAt(last(n,0),d,k)
    if(f=="Eq")return every(k,bin(x,"==",y),top)
    if(f=="Ne")return neg(every(k,bin(x,"==",y),0))
    if(f=="LE.le" || f=="LT.lt"){
        i=arg(n,2);requireOp(i,f=="LE.le"?"Preorder.toLE":"Preorder.toLT")
        i=arg(i,2);requireOp(i,"PartialOrder.toPreorder")
        requireOp(arg(i,2),"Multiset.instPartialOrder")
        if(f=="LE.le")return every(k,bin(x,"<=",y),top)
        return bin(every(k,bin(x,"<=",y),0),"&&",neg(every(k,bin(y,"<=",x),0)))
    }
    if(f=="Disjoint"){
        requireOp(arg(n,2),"Multiset.instPartialOrder");requireOp(arg(n,3),"Multiset.instOrderBot")
        b=neg(positive(y))
    }else{
        requireOp(arg(n,2),"Multiset.instHasSubset")
        b=positive(y)
    }
    return every(k,bin(positive(x),"->",b),top)
}
