# A multiset is observed only through counts. Missing keys and zero counts
# are indistinguishable. In particular never compare the underlying maps.
BEGIN {
    sortOf["m"]="@Map<@Z,@N>";sortOf["e"]="@Z";sortOf["n"]="@N"
    sortOf["p"]=sortOf["u"]="@Set<@Z>"
    sortOf["list"]="@Seq<@Z>";sortOf["f"]=sortOf["pf"]=sortOf["partial"]="@Map<@Z,@Z>"
    sortOf["shift"]="@Z";sortOf["weight"]=sortOf["f"]
    sortOf["tuple"]="@Z";sortOf["bags"]="@Seq<@Map<@Z,@N>>"
    sortOf["kernelMap"]="@Map<@Z,@Map<@Z,@N>>"
    sortOf["tagged"]="@Z";sortOf["sumFn"]=sortOf["f"]
}
function resetFamily(    i){
    fresh=0
    # The pinned Multiset Insert instance is definitionally cons. Finset
    # and List instances retain their own duplicate handling.
    if($6~/(^|,)Multiset\.instInsert(,|$)/){
        for(i=1;i<=total;i++)if(op[i]=="Insert.insert" && ar[i]==5 && op[arg(i,3)]=="Multiset.instInsert"){
            check(arg(i,2),"Multiset")
            op[i]="Multiset.cons";child[i,2]=arg(i,4);child[i,3]=arg(i,5);ar[i]=3
        }
    }
    withCard=($6~/(^|,)Multiset\.(card|countP)(,|$)/)
    # A representative suffices where all observations factor through Perm.
    # Never inspect its order. Counts of each image are defined separately.
    representatives=($6~/(^|,)Multiset\.(map|filterMap|pmap|sum|prod|fold[lr]?)(,|$)/)
    composing=($6~/(^|,)Multiset\.(bind|join)(,|$)/)
    diagonal=($6~/(^|,)Multiset\.Nat\.antidiagonal(,|$)/)
    products=diagonal || ($6~/(^|,)(Multiset\.product|Multiset\.instSProd)(,|$)/)
    tagged=($6~/(^|,)Multiset\.disjSum(,|$)/)
    if(tagged){
        representatives=0
        for(i=1;i<=total;i++)
            if(op[i]=="Multiset.map" && ar[i]==4 && op[arg(i,1)]=="Sum")representatives=1
    }
    if(products)representatives=0
    if(composing)representatives=1
    delete orientation;delete operation;delete weighted
    if(representatives)withCard=1
    sortOf["m"]=representatives?"@Seq<@Z>":"@Map<@Z,@N>"
    delete images;delete aggregates;delete maxima;delete supports
    ranges=($6~/(^|,)Multiset\.range(,|$)/)
    extrema=($6~/(^|,)Multiset\.(inf|sup)(,|$)/)
    dual=($6~/(^|,)Multiset\.inf(,|$)/)
    divMode=($6~/(^|,)Multiset\.(gcd|lcm)(,|$)/)
    multiples=($6~/(^|,)Multiset\.lcm(,|$)/)
    domain=extrema || ranges || divMode || diagonal?"@N":"@Z"
    sortOf["e"]=domain
    sortOf["list"]=extrema?"@Seq<@N>":"@Seq<@Z>"
    sortOf["tuple"]=diagonal?"@N":"@Z"
    if(extrema || ranges || divMode){
        representatives=withCard=0
        sortOf["m"]="@Map<@N,@N>"
    }
    delete sums;delete tests
    delete localElement
}
function instance(n,d,    f,i){
    f=op[n]
    if(divMode && (f=="CancelCommMonoidWithZero" || f=="Nontrivial")){
        ref(arg(n,1),d,"T");return f
    }
    if(divMode && f=="NormalizedGCDMonoid"){
        ref(arg(n,1),d,"T");ref(arg(n,2),d,"CancelCommMonoidWithZero")
        return f
    }
    if(f=="LeftCommutative" || f=="RightCommutative"){
        i=ref(arg(n,3),d,"weight")
        if(i in orientation)reject("fold-ambiguity")
        orientation[i]=f;operation[d+1]=i
        return f
    }
    if(f=="Std.Commutative" || f=="Std.Associative"){
        operation[d+1]=ref(arg(n,2),d,"shift")
        return f
    }
    if(extrema && op[n]==(dual?"SemilatticeInf":"SemilatticeSup")){
        ref(arg(n,1),d,"T");return op[n]
    }
    if(extrema && op[n]==(dual?"OrderTop":"OrderBot")){
        requireOp(arg(n,2),"Preorder.toLE");order(arg(arg(n,2),2),d,"Preorder")
        return "limit"
    }
    if(op[n]~/^(AddCommMonoid|CommMonoid)$/){
        ref(arg(n,1),d,"T");return op[n]
    }
    if(op[n]=="DecidableEq"){ref(arg(n,1),d,"T");return "D"}
    if(op[n]=="DecidablePred"){
        predicate(arg(n,2),d,"probe")
        return "P"
    }
    if(op[n]~/^(Preorder|PartialOrder|LinearOrder)$/){
        ref(arg(n,1),d,"T");return op[n]
    }
    if(op[n]=="LocallyFiniteOrder"){
        ref(arg(n,1),d,"T");order(arg(n,2),d,"Preorder")
        return "interval"
    }
    unsupported(n)
}
function binder(n,d,    t,b,c){
    constraint=""
    if(tagged && op[n]=="Sum"){
        if(d!=outerDepth)reject("nested-sum")
        ref(arg(n,1),d,"T");ref(arg(n,2),d,"T")
        parameter("bool","isRight" (d+1))
        return "tagged"
    }
    if(tagged && op[n]=="pi" && op[arg(n,1)]=="Sum"){
        if(d!=outerDepth || !representatives)reject("nested-sum-function")
        ref(arg(arg(n,1),1),d,"T");ref(arg(arg(n,1),2),d,"T")
        ref(arg(n,2),d+1,"T")
        parameter(sortOf["sumFn"],"rightFn" (d+1))
        return "sumFn"
    }
    if(op[n]=="Multiset"){
        if(composing && op[arg(n,1)]=="Multiset"){
            if(d!=outerDepth)reject("nested-bags")
            ref(arg(arg(n,1),1),d,"T");return "bags"
        }
        if(ranges){check(arg(n,1),"Nat");return "m"}
        ref(arg(n,1),d,"T")
        if(withCard && !representatives){
            parameter("@Seq<@Z>","items" (d+1))
            constraint=enumeration(d+1)
        }
        return "m"
    }
    if(op[n]=="Nat")return "n"
    if(products && op[n]=="Prod"){
        if(d!=outerDepth)reject("nested-pair")
        if(diagonal){
            natPair(n)
            parameter("@N","snd" (d+1));return "tuple"
        }
        ref(arg(n,1),d,"T");ref(arg(n,2),d,"T")
        parameter("@Z","snd" (d+1));return "tuple"
    }
    if(op[n]=="List"){ref(arg(n,1),d,"T");return "list"}
    if(op[n]=="pi" && token[arg(n,1)]~/^v:/){
        t=arg(n,2)
        if(composing && op[t]=="Multiset"){
            if(d!=outerDepth)reject("nested-bind-function")
            ref(arg(n,1),d,"T");ref(arg(t,1),d+1,"T")
            return "kernelMap"
        }
        if(op[t]=="Option"){
            ref(arg(n,1),d,"T");ref(arg(t,1),d+1,"T")
            return "partial"
        }
        if(op[t]=="pi"){
            b=arg(t,1);c=arg(t,2)
            if(token[b]~/^v:[1-9]/ && token[c]~/^v:[1-9]/){
                ref(arg(n,1),d,"T");ref(b,d+1,"T");ref(c,d+2,"T")
                if($6~/(^|,)Multiset\.fold(,|$)/)return "shift"
                if($6~/(^|,)Multiset\.fold[lr](,|$)/)return "weight"
                reject("binary-function")
            }
            if(op[b]=="var" && ar[b]==1 && token[arg(b,1)]=="v:0" && token[c]~/^v:/){
                ref(arg(n,1),d,"T");ref(arg(b,0),d+1,"p");ref(c,d+2,"T")
                return "pf"
            }
        }
    }
    if(op[n]=="pi" && token[arg(n,1)]~/^v:/ && token[arg(n,2)]~/^v:[1-9]/){
        ref(arg(n,1),d,"T");ref(arg(n,2),d+1,"T")
        return "f"
    }
    if(op[n]=="Finset"){ref(arg(n,1),d,"T");return "u"}
    if(token[n]~/^v:/ && role[slot(n,d)]=="T")return "e"
    # Predicate specialization to finite support is only valid for a
    # universally quantified parameter, never a nested existential.
    if(op[n]=="pi" && token[arg(n,2)]=="u:0" && token[arg(n,1)]~/^v:/){
        ref(arg(n,1),d,"T");return "p"
    }
    return ""
}
function order(n,d,w,    f){
    f=op[n]
    if(f=="var"){ref(n,d,w);return}
    if(w=="Preorder" && f=="PartialOrder.toPreorder")return order(arg(n,2),d,"PartialOrder")
    if(w=="PartialOrder" && f~/^Semilattice(Inf|Sup)\.toPartialOrder$/)
        return order(arg(n,2),d,substr(f,1,index(f,".")-1))
    if((w=="SemilatticeInf" || w=="SemilatticeSup") && f=="Lattice.to" w)
        return order(arg(n,2),d,"Lattice")
    if(w=="Lattice" && f=="DistribLattice.toLattice")return order(arg(n,2),d,"DistribLattice")
    if(w=="DistribLattice" && f=="instDistribLatticeOfLinearOrder")return order(arg(n,2),d,"LinearOrder")
    reject("order-instance")
}
# A left or right commutative action specializes to translation by an
# integer weight. A commutative associative operation uses x + y + shift.
# The total increment is invariant under every permutation of the input.
function bagFold(n,d,    f,v,i,r,g,u,k){
    f=op[n];r=f~/foldr$/;v=f=="Multiset.fold"?2:3
    i=arg(n,v)
    if(op[i]=="lambda")return foldLambda(n,d,i,r)
    if(token[i]!~/^v:/)reject("fold-operator")
    if(role[slot(i,d)]=="shift"){
        k=ref(i,d,"shift")
        if(f=="Multiset.fold"){
            ref(arg(n,3),d,"Std.Commutative");ref(arg(n,4),d,"Std.Associative")
            if(operation[slot(arg(n,3),d)]!=k || operation[slot(arg(n,4),d)]!=k)reject("fold-instance")
        }else if(f!~/^List\./)reject("fold-instance")
        g=bin("~","+",k)
    }else{
        k=ref(i,d,"weight")
        if(orientation[k]!=(r?"LeftCommutative":"RightCommutative"))reject("fold-orientation")
        if(f~/^Multiset\./){
            ref(arg(n,4),d,orientation[k])
            if(operation[slot(arg(n,4),d)]!=k)reject("fold-instance")
        }
        g=mapValue(k,"~","~")
    }
    u=element(last(n,1),d)
    return bin(u,"+",aggregate(last(n,0),d,0,g))
}
function element(n,d,    f,i,x,y,m){
    f=op[n]
    if(products && (f=="Prod.fst" || f=="Prod.snd"))return coordinate(arg(n,3),d,f=="Prod.snd")
    if(divMode)return divScalar(n,d)
    if(ranges)return natural(n,d)
    if(extrema && f==(dual?"Multiset.inf":"Multiset.sup")){
        order(arg(n,2),d,dual?"SemilatticeInf":"SemilatticeSup");ref(arg(n,3),d,"limit")
        return maximum(arg(n,4),d)
    }
    if(extrema && f==(dual?"Top.top":"Bot.bot")){
        i=arg(n,2);requireOp(i,dual?"OrderTop.toTop":"OrderBot.toBot")
        ref(last(i,0),d,"limit");return zero
    }
    if(f=="var" && ar[n]==1)return transform(arg(n,0),d,element(arg(n,1),d))
    if(f=="var" && ar[n]==2){
        i=arg(n,0);m=role[slot(i,d)]
        x=element(arg(n,1),d)
        if(m=="pf")return proofMap(i,d,x)
        y=element(arg(n,2),d)
        if(m=="shift")return bin(bin(x,"+",y),"+",ref(i,d,"shift"))
        i=ref(i,d,"weight")
        if(orientation[i]=="LeftCommutative")return bin(mapValue(i,x,x),"+",y)
        if(orientation[i]=="RightCommutative")return bin(x,"+",mapValue(i,y,y))
        reject("fold-orientation")
    }
    if(f~/^(Multiset|List)\.fold[lr]?$/)return bagFold(n,d)
    if(f~/^(Multiset|List)\.(sum|prod)$/){
        m=f~/prod$/
        if(f~/^List/){
            monoid(arg(n,2),d,m,0);monoid(arg(n,3),d,m,1)
        }else ref(arg(n,2),d,m?"CommMonoid":"AddCommMonoid")
        return aggregate(last(n,0),d,m,"~")
    }
    if(f=="OfNat.ofNat"){
        ref(arg(n,1),d,"T")
        if(token[arg(n,2)]!~/^n:[01]$/)reject("numeral")
        m=token[arg(n,2)]=="n:1"
        i=arg(n,3);requireOp(i,m?"One.toOfNat1":"Zero.toOfNat0")
        monoid(arg(i,2),d,m,1)
        return m?"@Z(1)":"@Z(0)"
    }
    if(f=="HAdd.hAdd" || f=="HMul.hMul"){
        m=f=="HMul.hMul";i=arg(n,4)
        requireOp(i,m?"instHMul":"instHAdd");monoid(arg(i,2),d,m,0)
        x=element(arg(n,5),d);y=element(arg(n,6),d)
        return bin(x,m?"*":"+",y)
    }
    if(f=="Min.min" || f=="Max.max"){
        i=arg(n,2);requireOp(i,f=="Min.min"?"SemilatticeInf.toMin":"SemilatticeSup.toMax")
        order(arg(i,2),d,f=="Min.min"?"SemilatticeInf":"SemilatticeSup")
        return minmax(element(arg(n,3),d),element(arg(n,4),d),dual?"max":substr(f,5))
    }
    if(token[n]~/^v:/ && role[slot(n,d)]=="local")return localElement[slot(n,d)]
    return ref(n,d,"e")
}
function predicate(n,d,x){
    if(op[n]=="Eq" && ar[n]==2)return bin(element(arg(n,2),d),"==",x)
    if(op[n]=="lambda"){
        ref(arg(n,1),d,"T")
        localElement[d+1]=x;role[d+1]="local"
        return prop(arg(n,2),d+1,0)
    }
    return "contains(" ref(n,d,"p") ", " x ")"
}
function decision(n,d){
    if(ranges){requireOp(n,"instDecidableEqNat");return}
    if(op[n]=="lambda"){
        check(arg(n,2),"lambda")
        requireOp(arg(arg(n,2),2),"LinearOrder.toDecidableEq")
        ref(arg(arg(arg(n,2),2),2),d+2,"LinearOrder")
        return
    }
    ref(n,d,"D")
}
function predDecision(n,d,    f,i){
    f=op[n]
    if(f=="instDecidableTrue" || f=="instDecidableFalse")return
    if(f=="instDecidableNot"){predDecision(last(n,0),d);return}
    if(f=="instDecidableAnd" || f=="instDecidableOr"){
        predDecision(last(n,1),d);predDecision(last(n,0),d);return
    }
    if(f=="var" && ar[n]){
        i=arg(n,0)
        if(role[slot(i,d)]=="D" && ar[n]<=2){ref(i,d,"D");return}
        if(ar[n]==1){ref(i,d,"P");return}
        reject("predicate-instance")
    }
    if(op[n]=="lambda") {predDecision(arg(n,2),d+1);return}
    if(op[n]~/^LinearOrder\.toDecidable(LT|LE)$/){ref(arg(n,2),d,"LinearOrder");return}
    ref(n,d,"P")
}
function inInterval(n,d,k,    f){
    f=op[n]
    order(arg(n,2),d,"Preorder");ref(arg(n,3),d,"interval")
    return bin(bin(element(arg(n,4),d),substr(f,length(f)-1,1)=="c"?"<=":"<",k),
               "&&",bin(k,substr(f,length(f))=="c"?"<=":"<",element(arg(n,5),d)))
}
function inSet(n,d,k,    f,x,y){
    f=op[n]
    if(f=="var")return "contains(" ref(n,d,"u") ", " k ")"
    if(f=="Multiset.toFinset"){
        decision(arg(n,2),d)
        return positive(countAt(arg(n,3),d,k))
    }
    if(f=="Singleton.singleton" || f=="Insert.insert"){
        requireOp(arg(n,3),f=="Insert.insert"?"Finset.instInsert":"Finset.instSingleton")
        x=bin(k,"==",element(arg(n,4),d))
        return f=="Insert.insert"?bin(x,"||",inSet(arg(n,5),d,k)):x
    }
    if(f=="EmptyCollection.emptyCollection"){
        requireOp(arg(n,2),"Finset.instEmptyCollection");return "false"
    }
    if(f=="Union.union" || f=="Inter.inter"){
        requireOp(arg(n,2),"Finset.inst" substr(f,1,5));decision(arg(arg(n,2),2),d)
        return bin(inSet(arg(n,3),d,k),f=="Union.union"?"||":"&&",inSet(arg(n,4),d,k))
    }
    if(f=="Finset.filter"){
        predDecision(arg(n,3),d)
        return bin(inSet(arg(n,4),d,k),"&&",predicate(arg(n,2),d,k))
    }
    unsupported(n)
}
function setRelation(n,d,k,top,    f,x,y){
    f=op[n]
    x=inSet(last(n,1),d,k);y=inSet(last(n,0),d,k)
    if(f=="Eq")return every(k,iff(x,y),top)
    if(f=="Ne")return neg(every(k,iff(x,y),0))
    if(f=="HasSubset.Subset"){
        requireOp(arg(n,2),"Finset.instHasSubset")
        return every(k,bin(x,"==>",y),top)
    }
    if(f=="Disjoint"){
        requireOp(arg(n,2),"Finset.partialOrder");requireOp(arg(n,3),"Finset.instOrderBot")
        return every(k,bin(x,"==>",neg(y)),top)
    }
    if(f=="HasSSubset.SSubset"){
        requireOp(arg(n,2),"Finset.instHasSSubset")
        return strictSupport(k,x,y)
    }
    unsupported(n)
}
function strictSupport(k,x,y){
    return bin(every(k,bin(x,"==>",y),0),"&&",neg(every(k,bin(y,"==>",x),0)))
}
function positive(x){return bin(zero,"<",x)}
# All enumerations of a finite bag have the same size and predicate
# totals. Constrain every count, including zero outside the support.
function prefix(seq,s,p,    bounds,step){
    bounds=bin(bin("size(" s ")","==",bin("size(" seq ")","+",one)),"&&",bin("at(" s ", " zero ")","==",zero))
    step=bin("at(" s ", (j + " one "))","==",bin("at(" s ", j)","+",cond(p,one,zero)))
    return bin(bounds,"&&",quant("forall","@N","j",bin(bin("j","<","size(" seq ")"),"==>",step)))
}
function enumeration(i,    s,c,p){
    s="items" i;c="freq" i
    p=prefix(s,c,bin("at(" s ", j)","==","item"))
    p=bin(p,"&&",bin("at(" c ", size(" s "))","==",mapValue("m" i,"item",zero)))
    return quant("forall","@Z","item",quant("exists","@Seq<@N>",c,p))
}
function predPattern(n,d,    x){
    if(token[n]~/^v:/)return ref(n,d,"p")
    if(d!=outerDepth)reject("nested-count")
    return predicate(n,d,"~")
}
function evalPred(p,x){return p~/^p[0-9]+$/?"contains(" p ", " x ")":plug(p,x)}
function totalOf(n,d,p,    f,x,y,s,c,v,i){
    f=op[n]
    if(f=="Multiset.disjSum" && !p){
        ref(arg(n,1),d,"T");ref(arg(n,2),d,"T")
        return bin(totalOf(arg(n,3),d,""),"+",totalOf(arg(n,4),d,""))
    }
    if((f=="Multiset.attach" || f=="Multiset.toList") && !p)
        return totalOf(arg(n,2),d,"")
    if(f=="Multiset.ndinsert" && !p){
        decision(arg(n,2),d)
        x=element(arg(n,3),d);s=arg(n,4)
        return bin(totalOf(s,d,""),"+",cond(positive(countAt(s,d,x)),zero,one))
    }
    if(f=="SProd.sprod" && !p){
        requireOp(arg(n,4),"Multiset.instSProd")
        return bin(totalOf(arg(n,5),d,""),"*",totalOf(arg(n,6),d,""))
    }
    if(ranges && f=="Multiset.range" && !p)return natural(arg(n,1),d)
    if(f=="Multiset.dedup" && !p){
        decision(arg(n,2),d)
        return supportSize(arg(n,3),d)
    }
    if(f=="Multiset.ofList")return totalOf(arg(n,2),d,p)
    if(f=="Multiset.pmap" && !p){
        proofMap(arg(n,4),d,"~")
        return totalOf(arg(n,5),d,p)
    }
    if(f=="Multiset.map"){
        x=transform(arg(n,3),d,"~")
        return totalOf(arg(n,4),d,p?evalPred(p,x):"")
    }
    if(f=="var"){
        if(role[slot(n,d)]=="list")s=ref(n,d,"list")
        else {ref(n,d,"m");s=(representatives?"m":"items") slot(n,d)}
        if(!p)return "size(" s ")"
        if(p~/^p[0-9]+$/)c="subtotal" slot(n,d) p
        else{
            i=s "|" p
            if(!(i in tests))tests[i]="subtotalX" ++fresh
            c=tests[i]
        }
        if(!sums[c]++){
            parameter("@Seq<@N>",c)
            premise(prefix(s,c,evalPred(p,"at(" s ", j)")))
        }
        return "at(" c ", size(" s "))"
    }
    if(f=="Multiset.filter"){
        predDecision(arg(n,3),d)
        x=predPattern(arg(n,2),d)
        if(p)x=bin(evalPred(p,"~"),"&&",evalPred(x,"~"))
        return totalOf(arg(n,4),d,x)
    }
    if(f=="OfNat.ofNat")return countAt(n,d,"item")
    if(f=="Multiset.cons" || f=="Singleton.singleton" || f=="Multiset.replicate"){
        if(f=="Singleton.singleton")requireOp(arg(n,3),"Multiset.instSingleton")
        v=element(arg(n,f=="Multiset.cons"?2:ar[n]),d)
        x=f=="Multiset.replicate"?natural(arg(n,2),d):one
        if(p)x=cond(evalPred(p,v),x,zero)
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
    if(diagonal && (op[n]=="Prod.fst" || op[n]=="Prod.snd")){
        check(arg(n,1),"Nat");check(arg(n,2),"Nat")
        return coordinate(arg(n,3),d,op[n]=="Prod.snd")
    }
    if(diagonal && op[n]=="Multiset.card"){
        natPair(arg(n,1));check(arg(n,2),"Multiset.Nat.antidiagonal")
        return bin(natural(arg(arg(n,2),1),d),"+",one)
    }
    if(op[n]=="Finset.card"){
        check(arg(n,2),"Multiset.toFinset");decision(arg(arg(n,2),2),d)
        return supportSize(arg(arg(n,2),3),d)
    }
    if(op[n]=="List.countP")return totalOf(arg(n,3),d,decided(arg(n,2),d))
    if(op[n]=="List.length")return totalOf(arg(n,2),d,"")
    if(op[n]=="List.count"){
        requireOp(arg(n,2),"instBEqOfDecidableEq");decision(arg(arg(n,2),2),d)
        return imageCount(arg(n,4),d,element(arg(n,3),d),"~")
    }
    if(op[n]=="Multiset.card")return totalOf(arg(n,2),d,"")
    if(op[n]=="Multiset.countP"){
        predDecision(arg(n,3),d)
        return totalOf(arg(n,4),d,predPattern(arg(n,2),d))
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
    if(composing){
        if(f=="Multiset.bind")return bindCount(arg(n,3),arg(n,4),d,k,"~")
        if(f=="Multiset.join")return joinedCount(arg(n,2),d,k)
        if(f=="var" && ar[n]==1)return mappedCount(arg(n,0),d,element(arg(n,1),d),k)
    }
    if(ranges && f=="Multiset.range")return cond(bin(k,"<",natural(arg(n,1),d)),one,zero)
    if(ranges && f=="Multiset.map"){
        i=arg(n,3);check(i,"lambda");check(arg(i,1),"Nat")
        i=arg(i,2);check(i,"HAdd.hAdd")
        requireOp(arg(i,4),"instHAdd");requireOp(arg(arg(i,4),2),"instAddNat")
        if(token[arg(i,6)]!="v:0" || token[arg(i,5)]=="v:0")reject("range-shift")
        role[d+1]="local";x=natural(arg(i,5),d+1)
        return cond(bin(k,"<",x),zero,countAt(arg(n,4),d,bin(k,"-",x)))
    }
    if(extrema && f=="var" && role[slot(n,d)]=="list")return imageCount(n,d,k,"~")
    if(f=="Multiset.ofList" || f=="Multiset.map" || f=="Multiset.pmap" || f=="Multiset.filterMap" || (representatives && f=="var"))
        return imageCount(n,d,k,"~")
    if(f~/^Multiset\.I[co][co]$/)return cond(inInterval(n,d,k),one,zero)
    if(f=="Finset.val")return cond(inSet(arg(n,2),d,k),one,zero)
    if(f=="EmptyCollection.emptyCollection"){
        requireOp(arg(n,2),"Multiset.instEmptyCollection");return zero
    }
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
        predDecision(arg(n,3),d)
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
        if(v=="Sub")decision(arg(i,2),d)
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
        i=arg(n,2);requireOp(i,"Multiset.inst" substr(f,1,5));decision(arg(i,2),d)
        return minmax(countAt(arg(n,3),d,k),countAt(arg(n,4),d,k),f=="Inter.inter"?"min":"max")
    }
    if(f=="ite")return cond(testCondition(arg(n,2),d),countAt(arg(n,4),d,k),countAt(arg(n,5),d,k))
    unsupported(n)
}
function every(k,x,top){
    if(top){parameter(domain,k);return x}
    return quant("forall",domain,k,x)
}
function maximum(n,d,    k,p,v,key){
    if(d!=outerDepth)reject("nested-extremum")
    key=countAt(n,d,"probe")
    if(key in maxima)return maxima[key]
    v="peak" ++fresh;k="value" fresh;maxima[key]=v
    parameter("@N",v)
    p=bin(positive(countAt(n,d,k)),"==>",bin(k,"<=",v))
    premise(quant("forall","@N",k,p))
    premise(bin(bin(v,"==",zero),"||",positive(countAt(n,d,v))))
    return v
}
function supportSize(n,d,    k,v,key,c,x,y){
    if(d!=outerDepth)reject("nested-support")
    key=countAt(n,d,"probe")
    if(!(key in supports)){
        v="support" ++fresh;k="value" fresh;supports[key]=v
        parameter("@Seq<@Z>",v)
        c="ones" fresh
        x=prefix(v,c,bin("at(" v ", j)","==",k))
        y=bin("at(" c ", size(" v "))","==",cond(positive(countAt(n,d,k)),one,zero))
        premise(quant("forall","@Z",k,quant("exists","@Seq<@N>",c,bin(x,"&&",y))))
    }
    return "size(" supports[key] ")"
}
function otherProp(n,d,top,    f,x,y,i,k,b){
    f=op[n]
    if(tagged){
        b=taggedProp(n,d,top)
        if(b!="")return b
    }
    if(products && f=="Membership.mem" && op[arg(n,1)]=="Prod"){
        requireOp(arg(n,3),"Multiset.instMembership");i=arg(n,5)
        if(diagonal){
            natPair(arg(n,1));check(arg(n,2),"Multiset")
            natPair(arg(arg(n,2),1));natPair(arg(arg(n,3),1))
        }
        return positive(pairCount(arg(n,4),d,coordinate(i,d,0),coordinate(i,d,1)))
    }
    if(products && ((f=="Multiset.Nodup" && op[arg(n,1)]=="Prod") ||
       (f=="Eq" && op[arg(n,1)]=="Multiset" && op[arg(arg(n,1),1)]=="Prod")))
        return productProp(n,d,top)
    if(divMode && (f=="Dvd.dvd" || ((f=="Eq" || f=="Ne") && op[arg(n,1)]=="var")))
        return divProp(n,d,top)
    if(f=="Eq" && token[arg(n,1)]=="u:0")return iff(prop(arg(n,2),d,0),prop(arg(n,3),d,0))
    if(f=="Eq" && op[arg(n,1)]=="Option"){
        i=arg(n,2);b=arg(n,3);check(i,"var")
        if(ar[i]!=1)reject("partial-arity")
        x=ref(arg(i,0),d,"partial");y=element(arg(i,1),d)
        k="contains(" x ", " y ")"
        if(op[b]=="Option.none")return neg(k)
        check(b,"Option.some")
        return bin(k,"&&",bin("at(" x ", " y ")","==",element(arg(b,2),d)))
    }
    if(f=="Function.Injective"){
        i=arg(n,3);x="left" ++fresh;y="right" fresh
        b=bin(transform(i,d,x),"==",transform(i,d,y))
        return quant("forall","@Z",x,quant("forall","@Z",y,bin(b,"==>",bin(x,"==",y))))
    }
    if(f=="Eq" && op[arg(n,1)]=="List"){
        if(op[arg(n,2)]=="Multiset.toList"){
            i=arg(arg(n,2),2);b=arg(n,3);k="key" ++fresh
            if(op[b]=="List.nil")y=zero
            else{
                check(b,"List.cons");check(arg(b,3),"List.nil")
                y=cond(bin(k,"==",element(arg(b,2),d)),one,zero)
            }
            return every(k,bin(countAt(i,d,k),"==",y),top)
        }
        x=ref(arg(n,2),d,"list");b=arg(n,3)
        if(op[b]=="List.nil")return bin("size(" x ")","==",zero)
        check(b,"List.cons");check(arg(b,3),"List.nil")
        return bin(bin("size(" x ")","==",one),"&&",bin("at(" x ", " zero ")","==",element(arg(b,2),d)))
    }
    if(f=="Eq" && op[arg(n,1)]=="Bool"){
        check(arg(n,2),"List.isEmpty");check(arg(n,3),"Bool.true")
        if(op[arg(arg(n,2),2)]=="Multiset.toList"){
            k="key" ++fresh
            return every(k,bin(countAt(arg(arg(arg(n,2),2),2),d,k),"==",zero),top)
        }
        return bin("size(" ref(arg(arg(n,2),2),d,"list") ")","==",zero)
    }
    if(f=="List.Nodup" || f=="List.Perm" || f=="List.Subperm" || f=="List.Disjoint" ||
       (f=="HasSubset.Subset" && op[arg(n,1)]=="List")){
        k="key" ++fresh
        if(f=="List.Nodup")return every(k,bin(imageCount(arg(n,2),d,k,"~"),"<=",one),top)
        x=imageCount(last(n,1),d,k,"~");y=imageCount(last(n,0),d,k,"~")
        if(f=="List.Perm" || f=="List.Subperm")return every(k,bin(x,f=="List.Perm"?"==":"<=",y),top)
        if(f=="HasSubset.Subset")requireOp(arg(n,2),"List.instHasSubset")
        return every(k,bin(positive(x),"==>",f=="List.Disjoint"?neg(positive(y)):positive(y)),top)
    }
    if(f=="var" && ar[n]==1)return predicate(arg(n,0),d,element(arg(n,1),d))
    if(f=="Membership.mem"){
        if(op[arg(n,2)]=="List"){
            requireOp(arg(n,3),"List.instMembership")
            return positive(imageCount(arg(n,4),d,element(arg(n,5),d),"~"))
        }
        if(op[arg(n,2)]=="Finset"){
            requireOp(arg(n,3),"Finset.instMembership")
            return inSet(arg(n,4),d,element(arg(n,5),d))
        }
        requireOp(arg(n,3),"Multiset.instMembership")
        i=arg(n,4)
        if(op[i]=="Multiset.powerset" || op[i]=="Multiset.powersetCard"){
            k="key" ++fresh;b=arg(n,5)
            x=bin(countAt(b,d,k),"<=",countAt(last(i,0),d,k))
            y=every(k,x,top)
            if(op[i]=="Multiset.powerset")return y
            if(!withCard)reject("powerset-card")
            return bin(y,"&&",bin(totalOf(b,d,""),"==",natural(arg(i,2),d)))
        }
        return positive(countAt(arg(n,4),d,element(arg(n,5),d)))
    }
    k="key" ++fresh
    if(f=="Finset.Nonempty")return quant("exists","@Z",k,inSet(arg(n,2),d,k))
    if(f=="Multiset.Nodup"){
        i=arg(n,2)
        if(op[i]=="Multiset.attach")i=arg(i,2)
        return every(k,bin(countAt(i,d,k),"<=",one),top)
    }
    if(f!~/^(Eq|Ne|LE\.le|LT\.lt|HasSubset\.Subset|HasSSubset\.SSubset|Disjoint)$/)unsupported(n)
    if(op[arg(n,1)]=="Finset")return setRelation(n,d,k,top)
    if(op[arg(n,1)]=="var" && (f=="LT.lt" || f=="LE.le")){
        ref(arg(n,1),d,"T");i=arg(n,2)
        requireOp(i,f=="LT.lt"?"Preorder.toLT":"Preorder.toLE")
        order(arg(i,2),d,"Preorder")
        return bin(element(arg(n,dual?4:3),d),f=="LT.lt"?"<":"<=",element(arg(n,dual?3:4),d))
    }
    check(arg(n,1),"Multiset")
    x=countAt(last(n,1),d,k);y=countAt(last(n,0),d,k)
    if(f=="Eq")return every(k,bin(x,"==",y),top)
    if(f=="Ne")return neg(every(k,bin(x,"==",y),0))
    if(f=="HasSSubset.SSubset"){
        requireOp(arg(n,2),"Multiset.instHasSSubset")
        return strictSupport(k,positive(x),positive(y))
    }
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
    return every(k,bin(positive(x),"==>",b),top)
}

# Only the canonical superclass projections of the commutative operations
# on integers are allowed. Multiplication and addition have distinct units.
function monoid(i,d,m,unit,    a,b,c){
    a=m?"MulOne":"AddZero";b=m?"Monoid":"AddMonoid";c=m?"CommMonoid":"AddCommMonoid"
    requireOp(i,a ".to" (unit?(m?"One":"Zero"):(m?"Mul":"Add")))
    i=arg(i,2);requireOp(i,a "Class.to" a)
    i=arg(i,2);requireOp(i,b ".to" a "Class")
    i=arg(i,2);requireOp(i,c ".to" b)
    return ref(arg(i,2),d,c)
}
function proofMap(n,d,x,    b){
    if(op[n]=="lambda"){
        ref(arg(n,1),d,"T");b=arg(n,2);check(b,"lambda")
        localElement[d+1]=x;role[d+1]="local";role[d+2]="proof"
        return element(arg(b,2),d+2)
    }
    return mapValue(ref(n,d,"pf"),x,x)
}
function transform(n,d,x,    f){
    f=op[n]
    if(f=="var")return mapValue(ref(n,d,"f"),x,x)
    if(f=="id")return x
    if(f=="Function.const")return element(arg(n,3),d)
    if(f=="Function.comp")return transform(arg(n,4),d,transform(arg(n,5),d,x))
    if(f=="lambda"){
        ref(arg(n,1),d,"T")
        localElement[d+1]=x;role[d+1]="local"
        return element(arg(n,2),d+1)
    }
    unsupported(n)
}
function plug(pattern,x,    parts,t,i,v){
    t=split(pattern,parts,"~")
    if(length(pattern)+(t-1)*length(x)>2048)reject("size")
    v=parts[1]
    for(i=2;i<=t;i++)v=v x parts[i]
    return v
}
function joinInstance(n,    i){
    i=arg(n,4)
    if(op[n]=="HAdd.hAdd"){
        requireOp(i,"instHAdd");requireOp(arg(i,2),"Multiset.instAdd")
    }else{
        requireOp(i,"instHAppendOfAppend");requireOp(arg(i,2),"List.instAppend")
    }
}
function itemsOf(n,d){
    if(role[slot(n,d)]=="list")return ref(n,d,"list")
    if(!representatives)reject("representative")
    return ref(n,d,"m")
}
function decided(n,d,    b){
    check(n,"lambda");b=arg(n,2);check(b,"Decidable.decide")
    if(token[last(arg(b,1),0)]!="v:0" || token[last(arg(b,2),0)]!="v:0")reject("decision")
    ref(arg(arg(b,2),0),d+1,"P")
    return ref(arg(arg(b,1),0),d+1,"p")
}
# Histogram of an arbitrary image, including collisions. Quantify the
# observed value *inside* the premise so a local key never escapes.
function imageCount(n,d,k,g,guard,    f,s,t,v,id,m,c,i,x,y){
    f=op[n]
    if(f=="Multiset.map" && op[arg(n,1)]=="Subtype" && op[arg(n,4)]=="Multiset.attach"){
        if(guard)reject("nested-attach")
        i=arg(n,3)
        if(op[i]=="Subtype.val" && ar[i]==2)t=g
        else{
            check(i,"lambda");check(arg(i,1),"Subtype")
            i=arg(i,2);check(i,"var")
            if(ar[i]!=1)reject("attachment-function")
            x=arg(i,1);check(x,"Subtype.val")
            if(token[arg(x,3)]!="v:0")reject("attachment-projection")
            t=plug(g,transform(arg(i,0),d+1,"~"))
        }
        return imageCount(arg(arg(n,4),2),d,k,t)
    }
    if(tagged && f=="Multiset.map" && op[arg(n,1)]=="Sum"){
        if(guard)reject("nested-sum-function")
        s=arg(n,4);check(s,"Multiset.disjSum")
        i=arg(n,3);m=ref(i,d,"sumFn")
        x=imageCount(arg(s,3),d,k,plug(g,mapValue(m,"~","~")))
        y=imageCount(arg(s,4),d,k,plug(g,mapValue("rightFn" slot(i,d),"~","~")))
        return bin(x,"+",y)
    }
    if(tagged && f=="Multiset.map" && op[arg(n,3)]=="lambda"){
        t=arg(arg(n,3),2);check(t,"var")
        if(ar[t]!=1)reject("tag-map")
        i=arg(t,0);m=ref(i,d+1,"sumFn")
        t=arg(t,1)
        if(op[t]!~/^Sum\.in[lr]$/ || token[arg(t,3)]!="v:0")reject("tag-map")
        if(op[t]=="Sum.inr")m="rightFn" slot(i,d+1)
        return imageCount(arg(n,4),d,k,plug(g,mapValue(m,"~","~")),guard)
    }
    if(f=="Multiset.pmap" || f=="List.pmap"){
        if(guard)reject("nested-partial")
        return imageCount(arg(n,5),d,k,plug(g,proofMap(arg(n,4),d,"~")))
    }
    if(f=="Multiset.filterMap" || f=="List.filterMap"){
        if(guard)reject("nested-partial")
        i=arg(n,3);x="~"
        if(op[i]=="Function.comp"){x=transform(arg(i,5),d,x);i=arg(i,4)}
        if(op[i]=="Option.some")return imageCount(arg(n,4),d,k,plug(g,x))
        m=ref(i,d,"partial")
        return imageCount(arg(n,4),d,k,plug(g,"at(" m ", " x ")"),"contains(" m ", " x ")")
    }
    if(guard && f!~/^(var|OfNat.ofNat|List.nil|Multiset.ofList|Multiset.cons|List.cons|Multiset.map|List.map|HAdd.hAdd)$/)
        reject("partial-source")
    if(f=="List.range" && ranges && g=="~")return cond(bin(k,"<",natural(arg(n,1),d)),one,zero)
    if(f=="Multiset.ofList" || f=="List.reverse")return imageCount(arg(n,2),d,k,g,guard)
    if(f=="Multiset.map" || f=="List.map"){
        x=transform(arg(n,3),d,"~");t=plug(g,x)
        return imageCount(arg(n,4),d,k,t,guard?plug(guard,x):"")
    }
    if(f=="var"){
        if(d!=outerDepth && g!="~")reject("nested-image")
        s=itemsOf(n,d);id=s "|" g "|" guard
        if(!(id in images)){
            m="hist" ++fresh;images[id]=m
            c="tally" fresh;i="point" fresh
            parameter(extrema?"@Map<@N,@N>":"@Map<@Z,@N>",m)
            v=plug(g,"at(" s ", j)")
            y=bin(v,"==",i)
            if(guard)y=bin(plug(guard,"at(" s ", j)"),"&&",y)
            x=prefix(s,c,y)
            y=bin("at(" c ", size(" s "))","==",mapValue(m,i,zero))
            premise(quant("forall",extrema?"@N":"@Z",i,quant("exists","@Seq<@N>",c,bin(x,"&&",y))))
        }
        return mapValue(images[id],k,zero)
    }
    if(f=="OfNat.ofNat")return countAt(n,d,k)
    if(f=="List.nil")return zero
    if(f=="List.replicate")
        return cond(bin(k,"==",plug(g,element(arg(n,3),d))),natural(arg(n,2),d),zero)
    if(f=="Multiset.toList" && g=="~")return countAt(arg(n,2),d,k)
    if(f=="List.filter" && g=="~")
        return cond("contains(" decided(arg(n,2),d) ", " k ")",imageCount(arg(n,3),d,k,g),zero)
    if(f=="List.dedup" && g=="~"){
        decision(arg(n,2),d)
        return cond(positive(imageCount(arg(n,3),d,k,g)),one,zero)
    }
    if(f=="Insert.insert" && g=="~"){
        requireOp(arg(n,3),"List.instInsertOfDecidableEq_mathlib");decision(arg(arg(n,3),2),d)
        x=imageCount(arg(n,5),d,k,g)
        return cond(bin(bin(k,"==",element(arg(n,4),d)),"&&",bin(x,"==",zero)),one,x)
    }
    if(g=="~" && f~/^(List\.bagInter|List\.diff|Union\.union|Inter\.inter)$/){
        i=arg(n,2)
        if(f=="Union.union" || f=="Inter.inter"){
            requireOp(i,"List.inst" substr(f,1,5) "OfBEq_batteries");i=arg(i,2)
        }
        requireOp(i,"instBEqOfDecidableEq");decision(arg(i,2),d)
        x=imageCount(arg(n,3),d,k,g);y=imageCount(arg(n,4),d,k,g)
        if(f=="List.bagInter")return minmax(x,y,"min")
        if(f=="List.diff")return minus(x,y)
        return cond(positive(y),f=="Union.union"?y:x,f=="Union.union"?cond(positive(x),one,zero):zero)
    }
    if(f=="HAdd.hAdd" || f=="HAppend.hAppend"){
        joinInstance(n)
        return bin(imageCount(arg(n,5),d,k,g,guard),"+",imageCount(arg(n,6),d,k,g,guard))
    }
    if(f=="Multiset.cons" || f=="List.cons" || f=="Singleton.singleton" || f=="Multiset.replicate"){
        if(f=="Singleton.singleton")requireOp(arg(n,3),"Multiset.instSingleton")
        x=element(arg(n,f~/cons$/?2:ar[n]),d);v=bin(k,"==",plug(g,x))
        if(guard)v=bin(plug(guard,x),"&&",v)
        y=cond(v,f=="Multiset.replicate"?natural(arg(n,2),d):one,zero)
        return f~/cons$/?bin(imageCount(arg(n,3),d,k,g,guard),"+",y):y
    }
    if(f=="Multiset.erase"){
        ref(arg(n,2),d,"D")
        s=arg(n,3);v=element(arg(n,4),d)
        # A different preimage of the same key cannot trigger removal.
        x=imageCount(s,d,k,g)
        y=positive(imageCount(s,d,v,"~"))
        return cond(bin(y,"&&",bin(k,"==",plug(g,v))),minus(x,one),x)
    }
    if(f=="List.erase" && g=="~"){
        requireOp(arg(n,2),"instBEqOfDecidableEq");decision(arg(arg(n,2),2),d)
        x=imageCount(arg(n,3),d,k,g)
        return cond(bin(k,"==",element(arg(n,4),d)),minus(x,one),x)
    }
    unsupported(n)
}
# Left prefix evaluation is used only for commutative folds. List.Perm
# preserves each final result and all observations of a multiset.
function aggregate(n,d,m,g,    f,s,u,id,c,t,x,y,v,b){
    f=op[n];s=m?"*":"+";u=m?"@Z(1)":"@Z(0)"
    if(f=="Multiset.erase"){
        ref(arg(n,2),d,"D")
        if(d!=outerDepth || !representatives)reject("nested-aggregate")
        t=ref(arg(n,3),d,"m");v=element(arg(n,4),d)
        # Only the first occurrence contributes the neutral element.
        c="seen" ++fresh;parameter("@Seq<@N>",c)
        premise(prefix(t,c,bin("at(" t ", j)","==",v)))
        b=bin("at(" c ", j)","==",zero)
        return aggregate(arg(n,3),d,m,cond(bin(bin("~","==",v),"&&",b),u,g))
    }
    if(f=="Multiset.toList")return aggregate(arg(n,2),d,m,g)
    if(f=="Multiset.map" || f=="List.map"){
        t=plug(g,transform(arg(n,3),d,"~"))
        return aggregate(arg(n,4),d,m,t)
    }
    if(f=="Multiset.ofList" || f=="List.reverse")return aggregate(arg(n,2),d,m,g)
    if(f=="var"){
        if(d!=outerDepth)reject("nested-aggregate")
        t=itemsOf(n,d);id=s t "|" g
        if(!(id in aggregates)){
            c="acc" ++fresh;aggregates[id]=c
            parameter("@Seq<@Z>",c)
            premise(bin("size(" c ")","==",bin("size(" t ")","+",one)))
            premise(bin("at(" c ", " zero ")","==",u))
            v=plug(g,"at(" t ", j)")
            x=bin("at(" c ", (j + " one "))","==",bin("at(" c ", j)",s,v))
            premise(quant("forall","@N","j",bin(bin("j","<","size(" t ")"),"==>",x)))
        }
        return "at(" aggregates[id] ", size(" t "))"
    }
    if(f=="OfNat.ofNat"){countAt(n,d,"item");return u}
    if(f=="List.nil")return u
    if(f=="HAdd.hAdd" || f=="HAppend.hAppend"){
        joinInstance(n)
        return bin(aggregate(arg(n,5),d,m,g),s,aggregate(arg(n,6),d,m,g))
    }
    if(f=="Multiset.cons" || f=="List.cons")
        return bin(plug(g,element(arg(n,2),d)),s,aggregate(arg(n,3),d,m,g))
    if(f=="Singleton.singleton"){
        requireOp(arg(n,3),"Multiset.instSingleton")
        return plug(g,element(arg(n,4),d))
    }
    unsupported(n)
}
