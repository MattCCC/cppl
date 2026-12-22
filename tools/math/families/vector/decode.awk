# Preserve each Vector index as a domain constraint. Formal terms are
# authenticated before any erased proof argument is projected away.
BEGIN {
    sortOf["s"]="@Seq<@Z>";sortOf["e"]="@Z";sortOf["n"]=sortOf["i"]="@N"
    sortOf["f"]="@Map<@Z,@Z>";sortOf["p"]="@Set<@Z>"
    sortOf["idx"]=sortOf["dep"]="@Map<@N,@Map<@Z,@Z>>"
    sortOf["pair"]="@Map<@Z,@Map<@Z,@Z>>"
    sortOf["transition"]=sortOf["pair"]
    sortOf["partial"]=sortOf["pf"]=sortOf["f"]
    sortOf["rows"]="@Seq<@Seq<@Z>>";sortOf["blocks"]="@Map<@Z,@Seq<@Z>>"
    sortOf["tuple"]="@Z";sortOf["pairs"]="@Seq<@Z>"
    sortOf["b"]="bool"
    sortOf["rel"]="@Map<@Z,@Set<@Z>>"
    sortOf["cmpOrd"]=sortOf["cmpFn"]="@Map<@Z,@Map<@Z,@N>>"
    sortOf["truth"]="@Set<@Z>";sortOf["result"]="@Map<@Z,@Z>"
}
function resetFamily(){
    fresh=serial=0
    delete lengthAt;delete lawful;delete comparisons;delete body;delete len;delete pushed
    delete totals;delete hits;delete folds;delete localValue;delete width
    delete reflexive;delete partialEq;delete decisionPredicate;delete orderCarrier;delete orderRefl
    effectFolds=($6~/(^|,)Vector\.fold[lr]M(,|$)/ && $6~/(^|,)Monad(,|$)/)
    effects=effectFolds || ($6~/(^|,)Vector\.(allM|anyM|find(Some)?(Rev)?M[?])(,|$)/)
    effectType=effectInstance=0
    natMode=($5!~/ u:(1|[^ ]+\+1) /)
    sortOf["s"]=natMode?"@Seq<@N>":"@Seq<@Z>"
    sortOf["p"]=natMode?"@Set<@N>":"@Set<@Z>"
    empty=natMode?zero:"@Z(0)"
}
function relation(n,d,negative,    t){
    check(n,"lambda");t=arg(n,2);check(t,"lambda");t=arg(t,2)
    if(negative){check(t,"Not");t=arg(t,1)}
    check(t,"LT.lt");ref(arg(t,2),d+2,"LT")
    if(token[arg(t,3)]!="v:1" || token[arg(t,4)]!="v:0")reject("relation")
}
function instance(n,d,   i,t){
    if(op[n]=="Ord")return orderParameter(arg(n,1),d,"cmpOrd")
    if(op[n]=="Std.ReflCmp" || op[n]=="Std.ReflOrd")return orderPremise(n,d)
    if(op[n]=="DecidablePred" && ar[n]==2){
        ref(arg(n,1),d,"T")
        decisionPredicate[d+1]=ref(arg(n,2),d,"p")
        return "decPred"
    }
    if(effects && (op[n]=="Monad" || op[n]=="LawfulMonad"))return effectClass(n,d)
    if(op[n]~/^(Zero|Neg|Add|Mul|SMul|HMul)$/){
        for(i=1;i<=ar[n];i++)ref(arg(n,i),d,"T")
        return op[n]
    }
    if(op[n]=="LT" || op[n]=="LE"){ref(arg(n,1),d,"T");return op[n]}
    if(op[n]=="Std.IsLinearOrder"){ref(arg(n,2),d,"LE");return "linear"}
    if(op[n]=="Std.LawfulOrderLT"){ref(arg(n,2),d,"LT");ref(arg(n,3),d,"LE");return "order"}
    if(op[n]=="DecidableLT"){ref(arg(n,2),d,"LT");return "decLT"}
    if(op[n]~/^Std\.(Asymm|Antisymm|Irrefl)$/){
        relation(arg(n,2),d,op[n]=="Std.Antisymm")
        return "order"
    }
    if(op[n]=="Trans"){
        t=op[arg(arg(arg(n,4),2),2)]=="Not"
        for(i=4;i<=6;i++)relation(arg(n,i),d,t)
        return "order"
    }
    if(op[n]=="NeZero"){
        check(arg(n,1),"Nat")
        requireOp(arg(n,2),"Zero.ofOfNat0")
        premise(bin(natural(arg(n,3),d),"!=",zero))
        return "nz"
    }
    if(op[n]=="DecidableEq"){ref(arg(n,1),d,"T");return "D"}
    if(op[n]=="BEq"){ref(arg(n,1),d,"T");return "B"}
    if(op[n]=="ReflBEq" || op[n]=="PartialEquivBEq")return relationInstance(n,d)
    if(op[n]=="LawfulBEq"){
        i=ref(arg(n,2),d,"B")
        if(i in comparisons)reject("late-lawfulness")
        lawful[i]=1;return "L"
    }
    unsupported(n)
}
function comparison(n,d,   i){
    if(op[n]=="Subtype.instBEq")return comparison(last(n,0),d)
    if(op[n]=="instBEqOfDecidableEq"){
        if(natMode){requireOp(arg(n,2),"instDecidableEqNat");return}
        ref(arg(n,2),d,"D");return
    }
    i=ref(n,d,"B")
    if(lawful[i])return ""
    if(!(i in comparisons)){
        comparisons[i]="cmp" slot(n,d)
        parameter(sortOf["rel"],comparisons[i])
    }
    return comparisons[i]
}
function equality(n,d){
    if(comparison(n,d)!="")reject("unlawful-equality")
}
function compareAt(m,x,y){
    if(m in reflexive)return bin(bin(x,"==",y),"||",related(m,x,y))
    return m!=""?related(m,x,y):bin(x,"==",y)
}
function carrier(n,d){
    if(natMode)check(n,"Nat")
    else if(op[n]=="Subtype")ref(arg(n,1),d,"T")
    else ref(n,d,"T")
}
function subtype(n,d,x,    t){
    ref(arg(n,1),d,"T")
    t=arg(n,2);check(t,"lambda")
    role[d+1]="local";localValue[d+1]=x
    return prop(arg(t,2),d+1,0)
}
function binder(n,d,    f,i,t,a,b,c,h){
    constraint="";i=d+1;f=op[n]
    if(effects && f=="pi"){
        t=effectBinder(n,d)
        if(t!="")return t
    }
    if(f=="Nat")return "n"
    if(f=="Bool")return "b"
    if(f=="optParam"){check(arg(n,1),"Nat");return "n"}
    if(f=="Prod"){
        ref(arg(n,1),d,"T")
        if(op[arg(n,2)]!="Nat")ref(arg(n,2),d,"T")
        parameter(op[arg(n,2)]=="Nat"?"@N":"@Z","second" i)
        return "tuple"
    }
    if(f=="Subtype"){constraint=subtype(n,d,"e" i);return "e"}
    if(natMode && f=="pi" && op[arg(n,1)]=="Nat" && op[arg(n,2)]=="Bool")return "p"
    if(f=="Fin"){
        lengthAt[i]=natural(arg(n,1),d)
        constraint=bin("i" i,"<",lengthAt[i])
        return "i"
    }
    if(token[n]~/^v:/ && role[slot(n,d)]=="T")return "e"
    if(f=="pi" && op[arg(n,1)]=="Fin" && (token[arg(n,2)]~/^v:/ || op[arg(n,2)]=="Id")){
        t=arg(n,2)
        if(op[t]=="Id")t=arg(t,1)
        if(token[t]=="v:0")reject("dependent-codomain")
        ref(t,d+1,"T")
        lengthAt[i]=natural(arg(arg(n,1),1),d)
        constraint=bin("size(s" i ")","==",lengthAt[i])
        return "s"
    }
    if(f=="Vector" || f=="List" || f=="Array"){
        if(op[arg(n,1)]=="Prod"){
            t=arg(n,1);ref(arg(t,1),d,"T")
            if(op[arg(t,2)]!="Nat")ref(arg(t,2),d,"T")
            parameter(op[arg(t,2)]=="Nat"?"@Seq<@N>":"@Seq<@Z>","seconds" i)
            a="size(pairs" i ")"
            lengthAt[i]=f=="Vector"?natural(arg(n,2),d):a
            constraint=bin("size(seconds" i ")","==",lengthAt[i])
            if(f=="Vector")constraint=bin(bin(a,"==",lengthAt[i]),"&&",constraint)
            return "pairs"
        }
        if(op[arg(n,1)]=="Vector"){
            t=arg(n,1);ref(arg(t,1),d,"T");width[i]=natural(arg(t,2),d)
            a="rows" i;b="row" i
            lengthAt[i]=f=="Vector"?natural(arg(n,2),d):"size(" a ")"
            h=bin("size(at(" a ", " b "))","==",width[i])
            constraint=quant("forall","@N",b,bin(bin(b,"<",lengthAt[i]),"==>",h))
            if(f=="Vector")constraint=bin(bin("size(" a ")","==",lengthAt[i]),"&&",constraint)
            return "rows"
        }
        carrier(arg(n,1),d)
        lengthAt[i]="size(s" i ")"
        if(f=="Vector"){
            t=natural(arg(n,2),d)
            constraint=bin(lengthAt[i],"==",t)
            lengthAt[i]=t
        }
        if(op[arg(n,1)]=="Subtype"){
            h=constraint
            a=subtype(arg(n,1),d,"at(s" i ", sub" i ")")
            b=quant("forall","@N","sub" i,bin(bin("sub" i,"<",lengthAt[i]),"==>",a))
            constraint=h?bin(h,"&&",b):b
        }
        return "s"
    }
    if(f=="pi" && op[arg(n,2)]=="pi"){
        a=arg(n,1);t=arg(n,2);b=arg(t,1);c=arg(t,2)
        if(op[c]=="Id")c=arg(c,1)
        if(token[a]~/^v:/ && op[b]=="var" && ar[b]==1 && token[arg(b,1)]=="v:0" && token[c]~/^v:/){
            ref(a,d,"T");ref(arg(b,0),d+1,"p");ref(c,d+2,"T")
            return "pf"
        }
        if(token[b]~/^v:/ && token[b]!="v:0" && role[slot(b,d+1)]=="T"){
            if(op[c]=="Ordering"){
                if(ref(a,d,"T")!=ref(b,d+1,"T"))reject("comparator-type")
                return orderParameter(a,d,"cmpFn")
            }
            if(op[c]=="Bool"){ref(a,d,"T");return "rel"}
            if(op[a]=="Nat" && op[c]=="pi"){
                h=arg(c,1)
                check(h,"LT.lt");check(arg(h,1),"Nat");requireOp(arg(h,2),"instLTNat")
                if(token[arg(h,3)]!="v:1")reject("dependent-index")
                natural(arg(h,4),d+2)
                ref(arg(c,2),d+3,"T")
                return "dep"
            }
            if(op[c]=="var" && substr(token[c],3)>=2){
                ref(c,d+2,"T")
                if(op[a]=="Nat")return "idx"
                if(op[a]=="var"){ref(a,d,"T");return "pair"}
            }
        }
    }
    if(f=="pi" && op[arg(n,1)]=="Subtype"){
        carrier(arg(n,1),d)
        if(op[arg(n,2)]=="Bool")return "p"
        if(token[arg(n,2)]~/^v:[1-9]/){ref(arg(n,2),d+1,"T");return "f"}
    }
    if(f=="pi" && token[arg(n,1)]~/^v:/ && role[slot(arg(n,1),d)]=="T"){
        if(op[arg(n,2)]=="Vector"){
            t=arg(n,2);ref(arg(t,1),d+1,"T")
            role[d+1]="local";width[i]=natural(arg(t,2),d+1)
            a="blocks" i;b="key" i
            h=bin("size(at(" a ", " b "))","==",width[i])
            constraint=quant("forall","@Z",b,bin("contains(" a ", " b ")","==>",h))
            return "blocks"
        }
        if(op[arg(n,2)]=="Bool" || token[arg(n,2)]=="u:0")return "p"
        if(op[arg(n,2)]=="Option"){ref(arg(arg(n,2),1),d+1,"T");return "partial"}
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
    if(f=="Function.const")return scalar(arg(n,3),d)
    if(f=="Fin.succ")return bin(x,"+",one)
    if(f=="Fin.castSucc")return x
    if(f=="Fin.rev")return minus(minus(natural(arg(n,1),d),one),x)
    if(f=="var" && ar[n]==1)return binary(arg(n,0),d,"idx",natural(arg(n,1),d),x)
    if(f=="Subtype.val")return x
    if(f=="var")return mapValue(ref(n,d,"f"),x,x)
    if(f=="id")return x
    if(natMode && f=="Nat.succ")return bin(x,"+",one)
    if(f=="lambda"){
        carrier(arg(n,1),d)
        a=arg(n,2)
        if(token[a]=="v:0")return x
        if(!natMode && token[a]~/^v:/)return ref(a,d+1,"e")
        if(!natMode && op[arg(n,1)]=="Subtype"){
            role[d+1]="local";localValue[d+1]=x
            return element(a,d+1)
        }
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
# Evaluate the index expression in a map lambda. Keep its lexical index
# separate from the element and (for mapFinIdx) the proof argument.
function lambdaIndex(n,d,idx,x,    f,a,b){
    if(token[n]=="v:" idx)return x
    f=op[n]
    if(f!="HAdd.hAdd" && f!="HSub.hSub")return natural(n,d)
    check(arg(n,1),"Nat");check(arg(n,2),"Nat");check(arg(n,3),"Nat")
    requireOp(arg(n,4),f=="HAdd.hAdd"?"instHAdd":"instHSub")
    check(arg(arg(n,4),1),"Nat")
    requireOp(arg(arg(n,4),2),f=="HAdd.hAdd"?"instAddNat":"instSubNat")
    a=lambdaIndex(arg(n,5),d,idx,x);b=lambdaIndex(arg(n,6),d,idx,x)
    return f=="HAdd.hAdd"?bin(a,"+",b):minus(a,b)
}
function binary(n,d,kind,x,y,    v,t,b,j){
    if(op[n]=="lambda"){
        t=arg(n,2)
        if(kind=="idx" && op[t]=="Function.comp"){
            check(arg(n,1),"Nat")
            v=arg(t,4);b=arg(t,5)
            if(ar[v]!=1 || ar[b]!=1 || token[arg(v,1)]!="v:0" || token[arg(b,1)]!="v:0")
                reject("index-composition")
            return binary(arg(v,0),d+1,"idx",x,binary(arg(b,0),d+1,"idx",x,y))
        }
        if(kind=="idx" && op[t]=="var" && ar[t]==1){
            check(arg(n,1),"Nat");role[d+1]="index"
            return binary(arg(t,0),d+1,"idx",lambdaIndex(arg(t,1),d+1,0,x),y)
        }
        check(t,"lambda");b=arg(t,2)
        if(kind=="dep"){check(b,"lambda");b=arg(b,2)}
        if(kind=="dep" && op[b]=="var"){
            check(arg(n,1),"Nat");v=arg(arg(t,2),1)
            check(v,"LT.lt");requireOp(arg(v,2),"instLTNat")
            if(token[arg(v,3)]!="v:1")reject("dependent-index")
            role[d+1]="index";role[d+2]="local";role[d+3]="proof"
            if(ar[b]==2 && token[arg(b,1)]=="v:2" && token[arg(b,2)]=="v:1")
                return binary(arg(b,0),d+3,"idx",x,y)
            if(ar[b]!=3)reject("dependent-arity")
            j=arg(b,3)
            if(token[j]!="v:0" && op[j]!~/^Vector\.(mapFinIdx_append\._proof_[24]|mapFinIdx_(reverse|push)\._proof_2|(mapFinIdx_mk|getElem_toArray|getElem_toList)\._proof_1)$/)
                reject("index-witness")
            if(token[j]!="v:0" && token[last(j,0)]!="v:0")reject("index-witness")
            if(op[j]=="Vector.mapFinIdx_append._proof_4")check(arg(b,1),"HAdd.hAdd")
            else if(op[j]=="Vector.mapFinIdx_reverse._proof_2")check(arg(b,1),"HSub.hSub")
            else if(token[arg(b,1)]!="v:2")reject("index-witness")
            localValue[d+2]=y
            v=arg(b,2)
            if(op[v]=="var" && ar[v]==3 && token[arg(v,1)]=="v:2" && token[arg(v,2)]=="v:1" && token[arg(v,3)]=="v:0")
                return binary(arg(b,0),d+3,"dep",x,binary(arg(v,0),d+3,"dep",x,y))
            return binary(arg(b,0),d+3,"dep",lambdaIndex(arg(b,1),d+3,2,x),element(arg(b,2),d+3))
        }
        if(kind=="pair" && (op[b]=="var" || op[b]=="Vector.foldl_filterMap.match_1")){
            carrier(arg(n,1),d);carrier(arg(t,1),d+1)
            role[d+1]=role[d+2]="local";localValue[d+1]=x;localValue[d+2]=y
            return element(b,d+2)
        }
        if(kind=="pair" && op[b]=="Id.run")b=arg(b,2)
        if(kind=="pair" && op[b]=="Pure.pure"){
            requireOp(arg(b,1),"Id");v=arg(b,2);requireOp(v,"Applicative.toPure")
            v=arg(v,2);requireOp(v,"Monad.toApplicative");requireOp(arg(v,2),"Id.instMonad")
            b=arg(b,4)
        }
        if(op[b]!="var" || ar[b]!=(kind=="dep"?3:2))reject("binary-lambda")
        if(kind=="pair" && token[arg(b,1)]=="v:1" && token[arg(b,2)]=="v:0")
            return binary(arg(b,0),d+2,kind,x,y)
        if(kind=="pair" && token[arg(b,1)]=="v:0" && token[arg(b,2)]=="v:1")
            return binary(arg(b,0),d+2,kind,y,x)
        if(kind=="pair" && token[arg(b,1)]=="v:1" && op[arg(b,2)]=="var" && ar[arg(b,2)]==1 && token[arg(arg(b,2),1)]=="v:0")
            return binary(arg(b,0),d+2,kind,x,app(arg(arg(b,2),0),d+2,y))
        if(kind=="pair" && token[arg(b,2)]=="v:0" && op[arg(b,1)]=="var" && ar[arg(b,1)]==1 && token[arg(arg(b,1),1)]=="v:1")
            return binary(arg(b,0),d+2,kind,app(arg(arg(b,1),0),d+2,x),y)
        reject("binary-lambda")
    }
    v=ref(n,d,kind)
    return cond("contains(" v ", " x ")",mapValue("at(" v ", " x ")",y,y),y)
}
function fin(n,d,    f,x){
    if(op[n]=="var")return ref(n,d,"i")
    f=op[n]
    if(f=="Fin.last" && ar[n]==1)return natural(arg(n,1),d)
    if(f=="Fin.succ" || f=="Fin.castSucc" || f=="Fin.rev"){
        if(ar[n]!=2)reject("finite-index")
        x=ref(arg(n,2),d,"i")
        if(lengthAt[slot(arg(n,2),d)]!=natural(arg(n,1),d))reject("finite-bound")
        return app(n,d,x)
    }
    if(op[n]=="GetElem.getElem" && op[arg(n,3)]=="Fin")
        return readAt(indexing(n,d,0),natural(arg(n,7),d))
    if(op[n]=="Fin.mk")return natural(arg(n,2),d)
    if(op[n]=="Fin.cast")return fin(last(n,0),d)
    unsupported(n)
}
function divmod(x,m,div){
    return cond(bin(m,"==",zero),div?zero:x,bin(x,div?"/":"%",m))
}
function sumSteps(n,d,    f,i,s,l,k,c,x,y,v,z){
    if(d!=outerDepth)reject("nested-sum")
    f=op[n];s=sequence(last(n,0),d);l=len[s]
    if(f~/fold[lr]$/){
        i=arg(n,4);check(i,"lambda");i=arg(i,2);check(i,"lambda")
        i=arg(i,2);check(i,"HAdd.hAdd")
        requireOp(arg(i,4),"instHAdd");requireOp(arg(arg(i,4),2),"instAddNat")
        if(token[arg(i,5)]!=(f=="Vector.foldl"?"v:1":"v:0"))reject("fold-accumulator")
        role[d+1]=role[d+2]="local"
        v=natural(arg(i,6),d+2);z=natural(arg(n,5),d)
    }else{
        if(natMode){
            requireOp(last(n,2),"instAddNat");i=last(n,1)
            requireOp(i,"Zero.ofOfNat0");requireOp(arg(i,2),"instOfNatNat")
        }else {ref(last(n,2),d,"Add");ref(last(n,1),d,"Zero")}
        v=readAt(s,"j");z=empty
    }
    k="sum|" l "|" v "|" z
    if(!(k in totals)){
        c="sum" ++fresh;totals[k]=c
        parameter(z==zero || f~/fold[lr]$/?"@Seq<@N>":"@Seq<@Z>",c)
        premise(bin("size(" c ")","==",bin(l,"+",one)))
        premise(bin("at(" c ", " zero ")","==",z))
        y=bin("at(" c ", (j + " one "))","==",bin("at(" c ", j)","+",v))
        premise(quant("forall","@N","j",bin(bin("j","<",l),"==>",y)))
    }
    return "at(" totals[k] ", " l ")"
}
function otherNat(n,d,   f,s){
    f=op[n]
    if(f=="Vector.sum" && !natMode)return rowSum(n,d)
    if(f~/^Vector\.fold[lr]$/ || (natMode && f~/^(Vector|Array)\.sum$/))return sumSteps(n,d)
    if(f=="Prod.snd"){check(arg(n,2),"Nat");return component(arg(n,3),d,1)}
    if(f=="HDiv.hDiv" || f=="HMod.hMod"){
        check(arg(n,1),"Nat");s=f=="HDiv.hDiv"?"Div":"Mod"
        requireOp(arg(n,4),"instH" s);requireOp(arg(arg(n,4),2),"Nat.inst" s)
        return divmod(natural(arg(n,5),d),natural(arg(n,6),d),s=="Div")
    }
    if(f=="Fin.val")return fin(arg(n,2),d)
    if(f=="Array.size" || f=="List.length"){
        if(op[arg(n,1)]=="Prod")return lenOfPart(arg(n,2),d)
        if(op[arg(n,1)]=="Vector"){
            ref(arg(n,2),d,"rows");return lengthAt[slot(arg(n,2),d)]
        }
        s=sequence(arg(n,2),d)
        return len[s]
    }
    if(f=="Nat.pred")return minus(natural(arg(n,1),d),one)
    if(f~/^(Vector|Array|List)\.countP?$/)return tally(n,d)
    if(natMode && (f=="GetElem.getElem" || f=="Vector.get"))return element(n,d)
    unsupported(n)
}
function scalar(n,d,    i){
    if(natMode && op[n]=="OfNat.ofNat" && op[arg(n,1)]=="Fin"){
        if(token[arg(n,2)]!="n:0")reject("fin-literal")
        i=arg(n,3);requireOp(i,"Fin.instOfNat")
        i=arg(i,2);requireOp(i,"instNeZeroNatHAdd_1")
        requireOp(arg(i,3),"Nat.instNeZeroSucc")
        if(natural(arg(i,2),d)!=one)reject("fin-offset")
        return zero
    }
    if(natMode && op[n]=="Fin.last")return natural(arg(n,1),d)
    return natMode?natural(n,d):element(n,d)
}
# Prefix counts are auxiliary mathematical sequences. Never move a local
# quantifier's sequence or predicate into the outer law's premises.
function countSteps(l,c,p,    init,step){
    init=bin(bin("size(" c ")","==",bin(l,"+",one)),"&&",bin("at(" c ", " zero ")","==",zero))
    step=bin("at(" c ", (j + " one "))","==",bin("at(" c ", j)","+",cond(p,one,zero)))
    return bin(init,"&&",quant("forall","@N","j",bin(bin("j","<",l),"==>",step)))
}
function testAt(n,d,x,    f){
    f=op[n]
    if(f=="lambda"){
        carrier(arg(n,1),d)
        if(natMode)reject("natural-predicate")
        role[d+1]="local";localValue[d+1]=x
        return boolean(arg(n,2),d+1)
    }
    if(f=="Function.comp")return testAt(arg(n,4),d,app(arg(n,5),d,x))
    return "contains(" ref(n,d,"p") ", " x ")"
}
# Summing a mapped count uses a fresh prefix witness per row. The row
# domain can be empty, and no column is read at width zero.
function rowSum(n,d,   i,t,l,a,s,f,x,p,c,r,y){
    if(d!=outerDepth)reject("nested-sum")
    check(arg(n,1),"Nat");requireOp(last(n,2),"instAddNat")
    i=last(n,1);requireOp(i,"Zero.ofOfNat0");requireOp(arg(i,2),"instOfNatNat")
    t=last(n,0);check(t,"Vector.map");l=natural(arg(t,3),d)
    f=arg(t,4);a=arg(t,5);r="row" ++fresh
    if(op[f]=="Function.comp"){
        s=block(arg(f,5),d,readAt(sequence(a,d),r))
        f=arg(f,4)
    }else s=row(a,d,r)
    x=readAt(s,"j")
    if(op[f]=="Vector.countP")p=testAt(last(f,0),d,x)
    else{
        check(f,"Vector.count")
        p=compareAt(comparison(last(f,1),d),x,scalar(last(f,0),d))
    }
    c="sum" ++fresh;i="part" fresh
    parameter("@Seq<@N>",c)
    premise(bin("size(" c ")","==",bin(l,"+",one)))
    premise(bin("at(" c ", " zero ")","==",zero))
    y=bin("at(" c ", (" r " + " one "))","==",bin("at(" c ", " r ")","+","at(" i ", " len[s] ")"))
    y=quant("exists","@Seq<@N>",i,bin(countSteps(len[s],i,p),"&&",y))
    premise(quant("forall","@N",r,bin(bin(r,"<",l),"==>",y)))
    return "at(" c ", " l ")"
}
function tally(n,d,    f,s,l,x,p,k,c){
    if(d!=outerDepth)reject("nested-count")
    f=op[n];s=sequence(last(n,0),d);l=len[s];x=readAt(s,"j")
    if(f~/countP$/)p=testAt(last(n,1),d,x)
    else {
        p=compareAt(comparison(last(n,2),d),x,scalar(last(n,1),d))
    }
    return counted(l,p)
}
function counted(l,p,    k,c){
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
# The least matching index is unique, with the length as the absent case.
# Reuse the witness only for identical bounded predicates in the same scope.
function first(s,p,d,    l,k,i,c,q){
    if(d!=outerDepth)reject("nested-search")
    l=len[s];k=l "|" p
    if(k in hits)return hits[k]
    i="hit" ++fresh;hits[k]=i
    parameter("@N",i);premise(bin(i,"<=",l))
    q=make(l,p)
    premise(bin(bin(i,"<",l),"==>",readAt(q,i)))
    c=bin(bin("j","<",i),"==>",neg(readAt(q,"j")))
    premise(quant("forall","@N","j",c))
    return i
}
function foldStep(f,d,r,x,z,filter,    item,step){
    item=filter?"at(" filter ", " x ")":x
    step=binary(f,d,"pair",r?item:z,r?z:item)
    return filter?cond("contains(" filter ", " x ")",step,z):step
}
function fold(n,d,    a,f,s,l,r,init,v,x,z,k,c,step,src,filter,hi){
    if(d!=outerDepth)reject("nested-fold")
    r=op[n]~/foldrM?$/;a=op[n]~/^Vector/?4:3
    if(op[n]~/fold[lr]M$/){
        requireOp(arg(n,1),"Id");requireOp(arg(n,5),"Id.instMonad");a=6
    }
    f=arg(n,a);init=scalar(arg(n,a+1),d);src=arg(n,a+2)
    if(op[n]~/^Array/ && op[src]=="Array.filterMap"){
        filter=ref(arg(src,3),d,"partial")
        s=sequence(arg(src,4),d);l=len[s];hi=arg(n,r?6:7)
        if(natural(arg(src,5),d)!=zero || natural(arg(src,6),d)!=l || natural(arg(n,r?7:6),d)!=zero ||
           op[hi]!="Array.size" || !identicalTerm(src,arg(hi,2)))reject("array-range")
    }else{
        s=sequence(src,d);l=len[s]
        if(op[n]~/^Array/ && (natural(arg(n,r?7:6),d)!=zero || natural(arg(n,r?6:7),d)!=l))
            reject("array-range")
    }
    x=readAt(s,r?minus(minus(l,one),"j"):"j")
    k=l "|" init "|" foldStep(f,d,r,x,"acc",filter)
    if(!(k in folds)){
        c="fold" ++fresh;folds[k]=c
        parameter("@Seq<@Z>",c)
        premise(bin("size(" c ")","==",bin(l,"+",one)))
        premise(bin("at(" c ", " zero ")","==",init))
        z="at(" c ", j)"
        v=foldStep(f,d,r,x,z,filter)
        step=bin("at(" c ", (j + " one "))","==",v)
        premise(quant("forall","@N","j",bin(bin("j","<",l),"==>",step)))
    }
    return "at(" folds[k] ", " l ")"
}
function arithmetic(n,d,vector,    f,i,t,a,b,s,x,y){
    f=op[n]
    if(f=="OfNat.ofNat"){
        if(token[arg(n,2)]!="n:0")reject("numeral")
        i=arg(n,3);requireOp(i,"Zero.toOfNat0");i=arg(i,2)
        if(!vector){ref(i,d,"Zero");return "@Z(0)"}
        requireOp(i,"Vector.instZero");ref(last(i,0),d,"Zero")
        return make(natural(arg(i,2),d),"@Z(0)")
    }
    if(f=="Neg.neg"){
        i=arg(n,2)
        if(!vector){ref(i,d,"Neg");return bin("@Z(0)","-",element(arg(n,3),d))}
        requireOp(i,"Vector.instNeg");ref(last(i,0),d,"Neg")
        a=sequence(arg(n,3),d);return make(len[a],bin("@Z(0)","-",body[a]))
    }
    t=f=="HAdd.hAdd"?"Add":(f=="HSMul.hSMul"?"SMul":"Mul")
    i=arg(n,4)
    if(t=="Mul" && op[i]!="instHMul")t="HMul"
    else {requireOp(i,"instH" t);i=last(i,0)}
    if(vector){requireOp(i,"Vector.inst" t);i=last(i,0)}
    ref(i,d,t)
    s=t=="Add"?"+":"*"
    if(!vector)return bin(element(arg(n,5),d),s,element(arg(n,6),d))
    b=sequence(arg(n,6),d)
    if(t=="SMul" || t=="HMul")x=element(arg(n,5),d)
    else {a=sequence(arg(n,5),d);x=body[a]}
    return make(len[b],bin(x,s,body[b]))
}
function element(n,d,    f,s,i,a,b,c){
    f=op[n]
    if(f=="Vector.foldl_filterMap.match_1"){
        check(arg(n,2),"lambda");check(arg(n,4),"lambda");check(arg(n,5),"lambda")
        check(arg(arg(n,5),1),"Unit")
        i=option(arg(n,3),d)
        role[d+1]="local";localValue[d+1]=val[i]
        a=element(arg(arg(n,4),2),d+1)
        role[d+1]="unit"
        return cond(has[i],a,element(arg(arg(n,5),2),d+1))
    }
    if(f~/^Vector\.(attach_push|attachWith_map|reverse_attach|find[?]_pmap)\.match_1$/)return unpack(n,d,0)
    if(f=="Id.run"){
        i=arg(n,2)
        if(op[i]!~/^Vector\.fold[lr]M$/)unsupported(i)
        return fold(i,d)
    }
    if(f=="Vector.getD" || f=="Array.getD"){
        s=sequence(last(n,2),d);i=natural(last(n,1),d)
        return cond(bin(i,"<",len[s]),readAt(s,i),element(last(n,0),d))
    }
    if(f=="Option.getD" || f=="Option.get"){
        i=option(arg(n,2),d)
        if(f=="Option.get"){
            if(d!=outerDepth)reject("nested-option-get")
            if(!(has[i] in facts))reject("unguarded-option-get")
            return val[i]
        }
        return cond(has[i],val[i],element(arg(n,3),d))
    }
    if(f=="Vector.sum" || f=="Array.sum")return sumSteps(n,d)
    if(f~/^(OfNat\.ofNat|Neg\.neg|HAdd\.hAdd|HMul\.hMul|HSMul\.hSMul)$/)return arithmetic(n,d,0)
    if(f=="Prod.fst" || f=="Prod.snd")return component(arg(n,3),d,f=="Prod.snd")
    if(f=="Subtype.val" || f=="Subtype.mk")return element(arg(n,3),d)
    if(f~/^(Vector|Array|List)\.fold[lr]$/)return fold(n,d)
    if(f=="var"){
        if(!ar[n] && role[slot(n,d)]=="local")return localValue[slot(n,d)]
        if(ar[n]==2 || ar[n]==3){
            i=arg(n,0);a=role[slot(i,d)]
            if(a=="pf" && ar[n]==2){
                b=element(arg(n,1),d)
                return mapValue(ref(i,d,"pf"),b,b)
            }
            if(a!~/^(pair|idx|dep)$/ || (ar[n]==3)!=(a=="dep"))reject("binary-type")
            return binary(i,d,a,a=="pair"?element(arg(n,1),d):natural(arg(n,1),d),element(arg(n,2),d))
        }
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
        c=testCondition(arg(n,2),d)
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
function block(n,d,x,    v,t){
    if(op[n]=="Function.comp"){
        check(arg(n,4),"Vector.reverse")
        t=block(arg(n,5),d,x)
        return make(len[t],readAt(t,minus(minus(len[t],one),"~")))
    }
    if(op[n]=="lambda"){
        ref(arg(n,1),d,"T");role[d+1]="local";localValue[d+1]=x
        return sequence(arg(n,2),d+1)
    }
    v=ref(n,d,"blocks")
    return make(width[slot(n,d)],cond("contains(" v ", " x ")","at(at(" v ", " x "), ~)",x))
}
# A row retains its own column placeholder. During flattening ROW is
# distinct from that placeholder until the remainder has been substituted.
function row(n,d,i,    f,t,l,a,b,x){
    f=op[n]
    if(f=="var"){
        t=ref(n,d,"rows")
        return make(width[slot(n,d)],"at(at(" t ", " i "), ~)")
    }
    if(f=="Vector.mk")return row(arg(n,3),d,i)
    if(f=="List.toArray"){
        t=arg(n,2);check(t,"List.cons");check(arg(t,3),"List.nil")
        check(arg(n,1),"Vector")
        if(!identicalTerm(arg(n,1),arg(t,1)))reject("singleton-row")
        return sequence(arg(t,2),d)
    }
    if(f=="Vector.map"){
        t=arg(n,4)
        if(op[arg(n,1)]!="Vector")return block(t,d,readAt(sequence(arg(n,5),d),i))
        a=row(arg(n,5),d,i)
        if(op[t]=="Vector.reverse")return make(len[a],readAt(a,minus(minus(len[a],one),"~")))
        check(t,"Vector.map")
        return make(len[a],app(arg(t,4),d,body[a]))
    }
    if(f=="Vector.replicate")return sequence(arg(n,3),d)
    if(f=="Vector.reverse")return row(arg(n,3),d,minus(minus(natural(arg(n,2),d),one),i))
    if(f=="Vector.push"){
        l=natural(arg(n,2),d);a=row(arg(n,3),d,i);b=sequence(arg(n,4),d)
        return make(len[a],cond(bin(i,"<",l),body[a],body[b]))
    }
    if(f=="HAppend.hAppend"){
        requireOp(arg(n,4),"Vector.instHAppendHAddNat")
        l=natural(arg(arg(n,1),2),d)
        a=row(arg(n,5),d,i);b=row(arg(n,6),d,bin(i,"-",l))
        return make(len[a],cond(bin(i,"<",l),body[a],body[b]))
    }
    unsupported(n)
}
# A pair has two projections. Membership must use one common position.
function component(n,d,right,    f,a,x){
    f=op[n]
    if(!right && f~/^(Vector|Array)\.swapAt!?$/)return swapPart(n,d,0)
    if(f=="var"){
        x=ref(n,d,"tuple");return right?"second" slot(n,d):x
    }
    if(f=="Prod.mk"){
        a=arg(n,3+right)
        return op[arg(n,1+right)]=="Nat"?natural(a,d):element(a,d)
    }
    if(f=="GetElem.getElem"){
        check(arg(n,1),"Vector");requireOp(arg(n,5),"Vector.instGetElemNatLt")
        return readAt(part(arg(n,6),d,right),natural(arg(n,7),d))
    }
    unsupported(n)
}
function lenOfPart(n,d,    a){a=part(n,d,0);return len[a]}
function part(n,d,right,    f,t,a,b,v,l,i){
    f=op[n]
    if(f=="var"){
        v=ref(n,d,"pairs");i=slot(n,d)
        return make(lengthAt[i],"at(" (right?"seconds" i:v) ", ~)")
    }
    if(f=="Vector.zip")return sequence(arg(n,4+right),d)
    if(f=="Array.zip" || f=="List.zip"){
        a=sequence(arg(n,3),d);b=sequence(arg(n,4),d)
        return make(minmax(len[a],len[b],"min"),body[right?b:a])
    }
    if(f~/^(Vector|Array|List)\.zipIdx$/){
        a=sequence(last(n,1),d)
        return right?make(len[a],bin(natural(last(n,0),d),"+","~")):a
    }
    if(f=="Vector.map"){
        t=arg(n,4);requireOp(t,"Prod.map")
        a=part(arg(n,5),d,right)
        return make(len[a],app(arg(t,5+right),d,body[a]))
    }
    if(f=="Vector.mk" || f=="Vector.cast"){
        a=part(arg(n,f=="Vector.mk"?3:5),d,right)
        return make(natural(arg(n,2),d),body[a])
    }
    if(f~/^Vector\.to(Array|List)$/)return part(last(n,0),d,right)
    if(f=="HAppend.hAppend"){
        requireOp(arg(n,4),"Vector.instHAppendHAddNat")
        return append(part(arg(n,5),d,right),part(arg(n,6),d,right))
    }
    if(f=="Vector.replicate")return make(natural(arg(n,2),d),component(arg(n,3),d,right))
    unsupported(n)
}
function project(n,d,right){
    if(right && op[n]~/^(Vector|Array)\.swapAt!?$/)return swapPart(n,d,1)
    if(op[n]=="Prod.mk")return sequence(arg(n,3+right),d)
    if(op[n]=="Vector.unzip" || op[n]=="Array.unzip")return part(last(n,0),d,right)
    unsupported(n)
}
function swapPart(n,d,right,    f,m,a,i,x,h,l,v){
    f=op[n];m=f~/^Vector\./?3:2
    if(ar[n]!=m+(f~/!$/?2:3))reject("swap-arity")
    carrier(arg(n,1),d)
    a=sequence(arg(n,m),d)
    i=natural(arg(n,m+1),d);x=scalar(arg(n,m+2),d)
    if(f!~/!$/){
        h=arg(n,m+3)
        if(m==3){
            ref(h,d,"proof");l=len[a]
        }else{
            v=arg(n,2)
            if(op[h]=="Vector.getElem_mk._proof_2" && ar[h]==6)ref(arg(h,4),d,"proof")
            else if(op[h]=="Vector.toArray_eraseIdx._proof_1" && ar[h]==5){
                check(v,"Vector.toArray");v=arg(v,3)
            }else reject("swap-proof")
            if(!identicalTerm(v,arg(h,3)) || !identicalTerm(arg(n,3),last(h,1)))reject("swap-proof")
            l=natural(arg(h,2),d)
            ref(last(h,0),d,"proof")
        }
        if(!(bin(i,"<",l) in facts))reject("swap-bound")
    }
    if(right)return make(len[a],cond(bin(i,"==","~"),x,body[a]))
    return f~/!$/?cond(bin(i,"<",len[a]),readAt(a,i),x):readAt(a,i)
}
function samePair(t,a,b,d,top,    x,y){
    if(t=="scalar"){
        x=bin(component(a,d,0),"==",component(b,d,0))
        y=bin(component(a,d,1),"==",component(b,d,1))
    }else if(t=="Prod"){
        x=same(project(a,d,0),project(b,d,0),top)
        y=same(project(a,d,1),project(b,d,1),top)
    }else{
        x=same(part(a,d,0),part(b,d,0),top)
        y=same(part(a,d,1),part(b,d,1),top)
    }
    return bin(x,"&&",y)
}
# Array projections here have a statically known common row width.
# A generic ragged array cannot be indexed using quotient and remainder.
function arrayRows(n,d,    t,v,s,a,l,m,i,x){
    if(op[n]=="Array.flatten"){
        t=arg(n,2);check(t,"Array.map")
        check(arg(t,1),"Vector");check(arg(t,2),"Array")
        v=arg(t,3);check(v,"Vector.toArray")
        if(ar[v]!=2 || !identicalTerm(arg(v,2),arg(arg(t,1),2)))reject("row-width")
        if(!identicalTerm(arg(v,1),arg(n,1)) || !identicalTerm(arg(v,1),arg(arg(t,1),1)) ||
           !identicalTerm(arg(v,1),arg(arg(t,2),1)))reject("row-type")
        carrier(arg(v,1),d)
        m=natural(arg(v,2),d)
        s=arg(t,4)
        if(op[s]=="Vector.toArray")s=arg(s,3)
        ref(s,d,"rows");l=lengthAt[slot(s,d)]
        a=row(s,d,divmod("ROW",m,1))
    }else{
        t=arg(n,3);check(t,"lambda")
        if(ref(arg(t,1),d,"T")!=ref(arg(n,1),d,"T"))reject("flat-input")
        v=arg(t,2);check(v,"Vector.toArray")
        if(ref(arg(v,1),d+1,"T")!=ref(arg(n,2),d,"T"))reject("flat-output")
        m=natural(arg(v,2),d+1)
        s=arg(v,3)
        if(op[s]!="var" || ar[s]!=1 || token[arg(s,1)]!="v:0")reject("flat-function")
        ref(arg(s,0),d+1,"blocks")
        i=sequence(arg(n,4),d);l=len[i]
        a=block(arg(s,0),d+1,readAt(i,divmod("ROW",m,1)))
    }
    if(len[a]!=m)reject("row-width")
    x=readAt(a,divmod("~",m,0));gsub(/ROW/,"~",x)
    return make(bin(l,"*",m),x)
}
function sequence(n,d,    f,t,a,b,x,y,i,j,k,l,v,m){
    f=op[n]
    if(f~/^(OfNat\.ofNat|Neg\.neg|HAdd\.hAdd|HMul\.hMul|HSMul\.hSMul)$/)return arithmetic(n,d,1)
    if(f=="Prod.fst" || f=="Prod.snd")return project(arg(n,3),d,f=="Prod.snd")
    if(f=="Array.flatten" || f=="Array.flatMap")return arrayRows(n,d)
    if(f=="Vector.flatMap" || f=="Vector.flatten"){
        v=f=="Vector.flatMap"
        l=natural(arg(n,v?2:3),d);m=natural(arg(n,v?4:2),d)
        i=divmod("ROW",m,1)
        if(v && op[arg(n,1)]=="Vector"){
            t=arg(n,6)
            if(op[t]!="id" && !(op[t]=="lambda" && token[arg(t,2)]=="v:0"))reject("flat-function")
            a=row(arg(n,5),d,i)
        }else if(v)a=block(arg(n,6),d,readAt(sequence(arg(n,5),d),i))
        else a=row(arg(n,4),d,i)
        x=readAt(a,divmod("~",m,0));gsub(/ROW/,"~",x)
        return make(bin(l,"*",m),x)
    }
    if(f=="GetElem.getElem"){
        check(arg(n,1),"Vector");requireOp(arg(n,5),"Vector.instGetElemNatLt")
        return row(arg(n,6),d,natural(arg(n,7),d))
    }
    if(f=="var"){
        if(ar[n]==1)return block(arg(n,0),d,element(arg(n,1),d))
        if(role[slot(n,d)]=="row")return localValue[slot(n,d)]
        v=ref(n,d,"s")
        return make(lengthAt[slot(n,d)],"at(" v ", ~)")
    }
    if(f=="List.nil")return make(zero,empty)
    if(f=="Vector.emptyWithCapacity" || f=="Array.emptyWithCapacity"){
        carrier(arg(n,1),d);natural(arg(n,2),d)
        return make(zero,empty)
    }
    if(f=="List.cons"){
        a=sequence(arg(n,3),d)
        return make(bin(one,"+",len[a]),cond(bin("~","==",zero),scalar(arg(n,2),d),readAt(a,bin("~","-",one))))
    }
    if(f=="Vector.singleton")return make(one,scalar(arg(n,2),d))
    if(f=="Vector.finRange" || f~/^(Vector|Array|List)\.range$/)return make(natural(arg(n,1),d),"~")
    if(f=="Vector.range'" || f=="Array.range'")return make(natural(arg(n,2),d),bin(natural(arg(n,1),d),"+",bin(natural(arg(n,3),d),"*","~")))
    if(f=="Id.run"){
        a=arg(n,2);check(a,"Vector.ofFnM")
        requireOp(arg(a,1),"Id");requireOp(arg(a,4),"Id.instMonad")
        return sequence(arg(a,5),d)
    }
    if(f~/^(Vector|Array|List)\.ofFn$/){
        a=arg(n,3)
        if(op[a]!="lambda")return sequence(a,d)
        check(arg(a,1),"Fin");i=arg(a,2)
        if(op[i]=="Id.run")i=arg(i,2)
        if(op[i]!="var" || ar[i]!=1)reject("indexed-lambda")
        j=arg(i,1)
        if(op[j]=="Fin.castSucc")j=last(j,0)
        if(token[j]!="v:0")reject("indexed-lambda")
        b=arg(i,0);ref(b,d+1,"s")
        return make(natural(arg(n,1),d),"at(" ref(b,d+1,"s") ", ~)")
    }
    if(f=="ite" || f=="dite"){
        x=testCondition(arg(n,2),d)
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
    if(f~/^(Vector\.to(Array|List)|Array\.to(List|Vector)|List\.toArray|Array\.mk)$/)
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
    if(t=="attach" || t=="unattach")return sequence(last(n,0),d)
    if(t=="attachWith")return sequence(last(n,2),d)
    if(t=="pmap"){
        a=sequence(last(n,1),d);b=last(n,2)
        if(op[b]=="lambda"){
            check(arg(b,2),"lambda");role[d+1]="local";role[d+2]="proof"
            localValue[d+1]=body[a]
            return make(len[a],element(arg(arg(b,2),2),d+2))
        }
        return make(len[a],mapValue(ref(b,d,"pf"),body[a],body[a]))
    }
    if(t=="replicate")return make(natural(arg(n,2),d),scalar(arg(n,3),d))
    if(t=="replace"){
        m=comparison(last(n,3),d)
        a=sequence(last(n,2),d)
        x=scalar(last(n,1),d)
        # List.replace uses b == a on a :: as. Array.replace uses finIdxOf?.
        y=(f=="List.replace" && m!="")?related(m,x,body[a]):compareAt(m,body[a],x)
        i=first(a,y,d)
        return make(len[a],cond(bin("~","==",i),scalar(last(n,0),d),body[a]))
    }
    if(t=="mapIdx" || t=="mapFinIdx"){
        i=t=="mapIdx";a=sequence(last(n,!i),d)
        return make(len[a],binary(last(n,i),d,i?"idx":"dep","~",body[a]))
    }
    if(t=="zipWith"){
        a=sequence(last(n,1),d);b=sequence(last(n,0),d)
        l=len[a]==len[b]?len[a]:minmax(len[a],len[b],"min")
        return make(l,binary(last(n,2),d,"pair",body[a],body[b]))
    }
    if(t=="map"){
        if(op[arg(n,1)]=="Prod"){
            i=last(n,1);j=last(n,0)
            if(op[i]=="Prod.fst" || op[i]=="Prod.snd")return part(j,d,op[i]=="Prod.snd")
            if(op[i]=="Function.uncurry"){
                a=part(j,d,0);b=part(j,d,1)
                return make(len[a],binary(arg(i,4),d,"pair",body[a],body[b]))
            }
            unsupported(i)
        }
        a=sequence(last(n,0),d)
        return make(len[a],app(last(n,1),d,body[a]))
    }
    if(t=="leftpad" || t=="rightpad"){
        if(f~/^List\./ || ar[n]!=(v?5:4))reject("pad-arity")
        a=sequence(last(n,0),d)
        i=natural(last(n,2),d);x=scalar(last(n,1),d)
        b=make(minus(i,len[a]),x)
        k=t=="leftpad"?append(b,a):append(a,b)
        return make(minmax(i,len[a],"max"),body[k])
    }
    if(t=="take" || t=="drop" || t=="shrink"){
        a=sequence(arg(n,f~/^List\./?3:ar[n]-1),d)
        i=natural(arg(n,f~/^List\./?2:ar[n]),d)
        if(t!="drop")return make(minmax(i,len[a],"min"),body[a])
        return make(minus(len[a],i),readAt(a,bin(i,"+","~")))
    }
    if(t!~/^(push|pop|dropLast|reverse|tail|extract|set!?|setIfInBounds|swap|swapIfInBounds|insertIdx!?|eraseIdx!?)$/)unsupported(n)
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
    if(t=="set" || t=="set!" || t=="setIfInBounds")
        return make(l,cond(bin(i,"==","~"),scalar(arg(n,m+2),d),body[a]))
    if(t=="swap" || t=="swapIfInBounds"){
        j=natural(arg(n,m+2),d)
        x=cond(bin("~","==",i),readAt(a,j),cond(bin("~","==",j),readAt(a,i),body[a]))
        if(t=="swapIfInBounds"){
            if(f~/^List\./ || ar[n]!=m+2)reject("swap-domain")
            x=cond(bin(bin(i,"<",l),"&&",bin(j,"<",l)),x,body[a])
        }
        return make(l,x)
    }
    # Bang edits may panic. List edits are total but the same index
    # equations apply only inside the original explicit domain.
    if(t~/!$/ || f~/^List\./){
        sub(/!$/,"",t)
        if(!(bin(i,t=="insertIdx"?"<=":"<",l) in facts))reject("edit-bound")
    }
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
        p=bin(bin(j,"<",l),"==>",bin(readAt(a,j),"==",readAt(b,j)))
        return bin(quant("forall","@N",j,p),"&&",bin(readAt(a,l),"==",readAt(b,l)))
    }
    p=bin(j,"<",len[a])
    if(len[a]!=len[b])p=bin(p,"&&",bin(j,"<",len[b]))
    e=bin(p,"==>",bin(readAt(a,j),"==",readAt(b,j)))
    if(top)parameter("@N",j)
    else e=quant("forall","@N",j,e)
    return len[a]==len[b]?e:bin(bin(len[a],"==",len[b]),"&&",e)
}
function search(n,d,k,    f,s,i,p,x,u,m){
    f=op[n];s=sequence(last(n,0),d);p=last(n,1)
    if(f~/Rev/)s=make(len[s],readAt(s,minus(minus(len[s],one),"~")))
    x=body[s]
    if(op[p]=="Function.comp"){x=app(arg(p,5),d,x);p=arg(p,4)}
    u=f~/findSome/
    if(u && op[p]=="Option.guard"){p=arg(p,2);u=0}
    if(!u && op[p]=="lambda")i=first(s,testAt(p,d,x),d)
    else{
        m=ref(p,d,u?"partial":"p")
        i=first(s,"contains(" m ", " x ")",d)
    }
    has[k]=bin(i,"<",len[s])
    x=readAt(make(len[s],x),i)
    val[k]=f~/findFinIdx/?i:(u?"at(" m ", " x ")":readAt(s,i))
}
function option(n,d,    f,s,i,k,a,b,c){
    f=op[n];k=++fresh
    if(f~/^(Vector|Array|List)\.find(Rev|Some|SomeRev|FinIdx)?[?]$/)search(n,d,k)
    else if(f~/^(Vector|Array|List)\.finIdxOf[?]$/){
        s=sequence(last(n,f=="List.finIdxOf?"?0:1),d)
        i=first(s,compareAt(comparison(last(n,2),d),body[s],scalar(last(n,f=="List.finIdxOf?"?1:0),d)),d)
        has[k]=bin(i,"<",len[s]);val[k]=i
    }
    else if(f=="Option.none"){has[k]="false";val[k]=op[arg(n,1)]=="Fin"?zero:empty}
    else if(f=="Option.some"){has[k]="true";val[k]=op[arg(n,1)]=="Fin"?fin(arg(n,2),d):scalar(arg(n,2),d)}
    else if(f=="var" && ar[n]==1){
        a=ref(arg(n,0),d,"partial");b=scalar(arg(n,1),d)
        has[k]="contains(" a ", " b ")";val[k]="at(" a ", " b ")"
    }else if(f=="Option.guard"){
        val[k]=element(arg(n,3),d);has[k]=testAt(arg(n,2),d,val[k])
    }else if(f=="Option.pmap" || f=="Option.pbind"){
        return proofOption(n,d,k)
    }else if(f=="Option.or"){
        a=option(arg(n,2),d);b=option(arg(n,3),d)
        has[k]=bin(has[a],"||",has[b]);val[k]=cond(has[a],val[a],val[b])
    }else if(f=="Option.map"){
        a=option(arg(n,4),d);b=arg(n,3);has[k]=has[a]
        if(op[b]~/^Fin\.(cast|castLE|castSucc)$/)val[k]=val[a]
        else if(op[b]=="Fin.natAdd")val[k]=bin(natural(arg(b,2),d),"+",val[a])
        else val[k]=app(b,d,val[a])
    }
    else if(f=="GetElem?.getElem?"){
        s=indexing(n,d,1);i=natural(arg(n,7),d)
        has[k]=bin(i,"<",len[s]);val[k]=readAt(s,i)
    }else if(f=="ite" || f=="dite"){
        c=testCondition(arg(n,2),d)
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
    return bin(iff(x,y),"&&",bin(bin(x,"&&",y),"==>",e))
}
function decisionFor(n,p,d){
    ref(n,d,"decPred")
    if(decisionPredicate[slot(n,d)]!=ref(p,d,"p"))reject("decision-predicate")
}
function decidedBool(n,d,goal,    f){
    f=op[n]
    if(f=="var" && ar[n]==1){
        if(op[goal]!="var" || ar[goal]!=1 || !identicalTerm(arg(n,1),arg(goal,1)))reject("decision-input")
        decisionFor(arg(n,0),arg(goal,0),d)
        return
    }
    if(f=="instDecidableEqBool")return
    if(f=="instDecidableNot"){decidedBool(last(n,0),d,arg(n,1));return}
    if(f=="Vector.instDecidableMemOfLawfulBEq"){equality(arg(n,3),d);ref(arg(n,4),d,"L");return}
    if(f=="Nat.decidableBallLT" || f=="Nat.decidableExistsLT'" ||
       f=="Vector.instDecidableForallForallMemOfDecidablePred" ||
       f=="Vector.instDecidableExistsAndMemOfDecidablePred"){
        if(f~/^Vector\./ && ar[n]==5 && op[arg(n,5)]=="var"){
            if(op[goal]!=(f~/Forall/?"pi":"Exists"))reject("decision-goal")
            carrier(arg(n,1),d)
            if(len[sequence(arg(n,3),d)]!=natural(arg(n,2),d))reject("decision-length")
            decisionFor(arg(n,5),arg(n,4),d)
            return
        }
        n=last(n,0)
        while(op[n]=="lambda")n=arg(n,2)
        requireOp(n,"instDecidableEqBool");return
    }
    reject("boolean-instance")
}
function related(m,x,y){
    return bin("contains(" m ", " x ")","&&","contains(at(" m ", " x "), " y ")")
}
# Membership, all and any depend only on surviving positions. This is
# not an indexing model for the filtered result. Both ranges must cover
# the whole array and each optional payload is read only under its guard.
function filteredTest(n,d,    f,c,a,mapped,s,fn,k,x,p,v,q,any,full,hi){
    f=op[n];c=f=="Array.contains";a=arg(n,c?3:2)
    mapped=op[a]=="Array.filterMap"
    if(!mapped && op[a]!="Array.filter")return ""
    if(ar[a]!=(mapped?6:5) || ar[n]!=(c?4:5))reject("filter-arity")
    s=sequence(last(a,2),d)
    if(natural(last(a,1),d)!=zero || natural(last(a,0),d)!=len[s])reject("filter-range")
    if(!c){
        hi=arg(n,5)
        if(natural(arg(n,4),d)!=zero || op[hi]!="Array.size")reject("array-range")
        # Compare prefix subtrees in this one binder context, including
        # the range operands and function identity.
        full=arg(hi,2)
        if(!identicalTerm(a,full))reject("array-range")
    }
    fn=last(a,3);k="pos" ++fresh;x=readAt(s,k)
    if(mapped){
        fn=ref(fn,d,"partial")
        p="contains(" fn ", " x ")";v="at(" fn ", " x ")"
    }else{
        p=testAt(fn,d,x);v=x
    }
    q=c?compareAt(comparison(arg(n,2),d),scalar(arg(n,4),d),v):testAt(arg(n,3),d,v)
    any=f!="Array.all"
    return quant(any?"exists":"forall","@N",k,bin(bin(k,"<",len[s]),any?"&&":"==>",bin(p,any?"&&":"==>",q)))
}
function identicalTerm(a,b,    i){
    if(token[a]!=token[b])return 0
    for(i=((a,0) in child)?0:1;(a,i) in child;i++)
        if(!identicalTerm(arg(a,i),arg(b,i)))return 0
    return 1
}
function boolean(n,d,    f,s,i,b,m,t){
    f=op[n]
    if(f~/^Array\.(any|all|contains)$/){
        b=filteredTest(n,d)
        if(b!="")return b
    }
    if(f=="Option.any"){
        i=option(arg(n,3),d)
        return bin(has[i],"&&",testAt(arg(n,2),d,val[i]))
    }
    if(f=="Vector.foldl_filterMap.match_1"){
        check(arg(n,2),"lambda");check(arg(arg(n,2),2),"Bool")
        check(arg(n,5),"lambda");check(arg(arg(n,5),1),"Unit")
        b=arg(arg(n,5),2)
        if(op[b]!~/^Bool\.(true|false)$/)reject("filter-default")
        i=option(arg(n,3),d)
        return bin(has[i],op[b]=="Bool.true"?"==>":"&&",testAt(arg(n,4),d,val[i]))
    }
    if(f~/^Vector\.(attach_push|attachWith_map|find[?]_pmap)\.match_1$/)return unpack(n,d,1)
    if(f~/^(Vector|Array|List)\.lex$/)return lexBool(n,d)
    if(f=="Decidable.decide"){decidedBool(arg(n,2),d,arg(n,1));return prop(arg(n,1),d,0)}
    if(f=="Vector.isPrefixOf" || f=="Array.isPrefixOf"){
        carrier(arg(n,1),d)
        m=comparison(last(n,2),d)
        s=sequence(last(n,1),d);t=sequence(last(n,0),d)
        i="pos" ++fresh
        b=compareAt(m,readAt(s,i),readAt(t,i))
        return bin(bin(len[s],"<=",len[t]),"&&",quant("forall","@N",i,bin(bin(i,"<",len[s]),"==>",b)))
    }
    if(f=="var" && ar[n]==2)
        return related(ref(arg(n,0),d,"rel"),element(arg(n,1),d),element(arg(n,2),d))
    if(f=="Vector.isEqv" || f=="Array.isEqv"){
        s=sequence(last(n,2),d);t=sequence(last(n,1),d)
        i="pos" ++fresh
        b=relationAt(last(n,0),d,readAt(s,i),readAt(t,i))
        return bin(bin(len[s],"==",len[t]),"&&",quant("forall","@N",i,bin(bin(i,"<",len[s]),"==>",b)))
    }
    if(f=="var" && !ar[n])return ref(n,d,"b")
    if(f=="Option.isSome" || f=="Option.isNone"){
        i=option(arg(n,2),d)
        return f=="Option.isSome"?has[i]:neg(has[i])
    }
    if(f=="Bool.true" || f=="Bool.false")return substr(f,6)
    if(f=="Bool.and" || f=="Bool.or")return bin(boolean(arg(n,1),d),f=="Bool.and"?"&&":"||",boolean(arg(n,2),d))
    if(f=="Bool.not")return neg(boolean(arg(n,1),d))
    if(f=="BEq.beq" || f=="bne"){
        if(op[arg(n,1)]=="Nat"){
            i=arg(n,2);requireOp(i,"instBEqOfDecidableEq");requireOp(arg(i,2),"instDecidableEqNat")
            b=bin(natural(arg(n,3),d),"==",natural(arg(n,4),d))
        }else if(op[arg(n,1)]~/^(Vector|Array|List)$/)b=sequenceBEq(n,d)
        else b=compareAt(comparison(arg(n,2),d),scalar(arg(n,3),d),scalar(arg(n,4),d))
        return f=="bne"?neg(b):b
    }
    if(f=="ite"){
        b=testCondition(arg(n,2),d)
        return bin(bin(b,"&&",boolean(arg(n,4),d)),"||",bin(neg(b),"&&",boolean(arg(n,5),d)))
    }
    if(f=="var" && ar[n]==1)return "contains(" ref(arg(n,0),d,"p") ", " scalar(arg(n,1),d) ")"
    if(f~/^(Vector|Array|List)\.(any|all)$/){
        if(f~/^Vector/ && op[arg(n,1)]=="Vector"){
            m=arg(n,4);check(m,"lambda");check(arg(m,1),"Vector")
            i="pos" ++fresh;s=natural(arg(n,2),d)
            role[d+1]="row";localValue[d+1]=row(arg(n,3),d,i)
            b=boolean(arg(m,2),d+1)
            return quant(f~/any$/?"exists":"forall","@N",i,bin(bin(i,"<",s),f~/any$/?"&&":"==>",b))
        }
        s=sequence(arg(n,f~/^Vector/?3:2),d)
        if(f~/^Array/ && (natural(arg(n,4),d)!=zero || natural(arg(n,5),d)!=len[s]))reject("array-range")
        m=arg(n,f~/^Vector/?4:3);i="pos" ++fresh
        b=testAt(m,d,readAt(s,i))
        return quant(f~/any$/?"exists":"forall","@N",i,bin(bin(i,"<",len[s]),f~/any$/?"&&":"==>",b))
    }
    if(f~/^(Vector|Array|List)\.contains$/){
        m=comparison(last(n,2),d)
        s=sequence(last(n,1),d);b=scalar(last(n,0),d)
        if(m=="")return member(s,b)
        # contains compares the needle on the left. count and finIdxOf?
        # compare it on the right, and symmetry is not a BEq law.
        i="pos" ++fresh
        return quant("exists","@N",i,bin(bin(i,"<",len[s]),"&&",compareAt(m,b,readAt(s,i))))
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
function lex(a,b,    i,j,p,q){
    aligned(len[a],len[b])
    i="lex" ++fresh;j="pre" fresh
    p=quant("forall","@N",j,bin(bin(j,"<",i),"==>",bin(readAt(a,j),"==",readAt(b,j))))
    q=bin(p,"&&",bin(readAt(a,i),"<",readAt(b,i)))
    return quant("exists","@N",i,bin(bin(i,"<",len[a]),"&&",q))
}
function otherProp(n,d,top,    f,t,a,b,x,y,r){
    f=op[n]
    if(f=="Std.ReflCmp" || f=="Std.ReflOrd")return orderConclusion(n,d,top)
    if(effects && f=="Eq" && op[arg(n,1)]=="var" && ar[arg(n,1)]==1)return effectEq(n,d)
    if(f=="LT.lt" || f=="LE.le"){
        t=op[arg(n,1)];a=arg(n,3);b=arg(n,4)
        if(t=="var"){
            ref(arg(n,2),d,f=="LT.lt"?"LT":"LE")
            return bin(element(a,d),f=="LT.lt"?"<":"<=",element(b,d))
        }
        if(t=="Fin" && f=="LT.lt"){
            requireOp(arg(n,2),"instLTFin")
            return bin(fin(a,d),"<",fin(b,d))
        }
        if(t!~/^(Vector|Array|List)$/)reject("order-type")
        requireOp(arg(n,2),t (f=="LT.lt"?".instLT":".instLE"))
        ref(last(arg(n,2),0),d,"LT")
        x=sequence(a,d);y=sequence(b,d)
        return f=="LT.lt"?lex(x,y):neg(lex(y,x))
    }
    if(f=="var" && ar[n]==1)return boolean(n,d)
    if(f~/^(Vector|List|Array)\.Perm$/)return permutation(sequence(last(n,1),d),sequence(last(n,0),d),top)
    if(f=="GT.gt"){
        check(arg(n,1),"Nat");requireOp(arg(n,2),"instLTNat")
        return bin(natural(arg(n,4),d),"<",natural(arg(n,3),d))
    }
    if(f=="Membership.mem"){
        t=op[arg(n,2)]
        if(t!~/^(List|Array|Vector)$/)reject("collection")
        requireOp(arg(n,3),t ".instMembership")
        if(op[arg(n,1)]=="Prod"){
            x="pairPos" ++fresh;y=arg(n,5)
            a=part(arg(n,4),d,0);b=part(arg(n,4),d,1)
            r=bin(bin(readAt(a,x),"==",component(y,d,0)),"&&",bin(readAt(b,x),"==",component(y,d,1)))
            return quant("exists","@N",x,bin(bin(x,"<",len[a]),"&&",r))
        }
        if(t=="Vector" && op[arg(n,1)]=="Vector"){
            x="rowPos" ++fresh;y=natural(arg(arg(n,2),2),d)
            r=same(row(arg(n,4),d,x),sequence(arg(n,5),d),0)
            return quant("exists","@N",x,bin(bin(x,"<",y),"&&",r))
        }
        return member(sequence(arg(n,4),d),scalar(arg(n,5),d))
    }
    if(f!="Eq" && f!="Ne")unsupported(n)
    t=op[arg(n,1)];a=arg(n,2);b=arg(n,3)
    if(t=="pi" && f=="Eq")return pointwise(arg(n,1),a,b,d,top)
    if(t=="Vector" && op[arg(arg(n,1),1)]=="Vector"){
        x="rowPos" ++fresh;y=natural(arg(arg(n,1),2),d)
        r=same(row(a,d,x),row(b,d,x),0)
        r=quant("forall","@N",x,bin(bin(x,"<",y),"==>",r))
    }else if(t=="Prod" && op[arg(arg(n,1),2)]~/^(Array|Vector)$/ && op[arg(arg(n,1),1)]=="var"){
        carrier(arg(arg(n,1),1),d)
        x=bin(component(a,d,0),"==",component(b,d,0))
        y=same(project(a,d,1),project(b,d,1),top && f=="Eq")
        r=bin(x,"&&",y)
    }else if(t=="Prod")
        r=samePair(op[arg(arg(n,1),1)]~/^(Vector|Array)$/?"Prod":"scalar",a,b,d,top && f=="Eq")
    else if(t~/^(Vector|List|Array)$/ && op[arg(arg(n,1),1)]=="Prod")
        r=samePair(t,a,b,d,top && f=="Eq")
    else if(t=="Subtype")r=bin(element(a,d),"==",element(b,d))
    else if(t~/^(List|Array|Vector)$/)r=same(sequence(a,d),sequence(b,d),top && f=="Eq")
    else if(t=="Option"){
        if(op[arg(arg(n,1),1)]!="Fin")carrier(arg(arg(n,1),1),d)
        r=sameOption(option(a,d),option(b,d))
    }else if(t=="Bool"){
        x=boolean(a,d);y=boolean(b,d)
        r=y=="true"?x:(y=="false"?neg(x):iff(x,y))
    }else if(t=="Ordering")r=bin(orderValue(a,d),"==",orderValue(b,d))
    else if(t=="Fin")r=bin(fin(a,d),"==",fin(b,d))
    else unsupported(arg(n,1))
    return f=="Eq"?r:neg(r)
}
