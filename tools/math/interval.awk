# Checked Set and Finset interval specializations. The carrier, order
# and finiteness instances must match the same concrete domain.
BEGIN {
    FS="\t"
    setop["c:Inter.inter@[0]"]="Inter"
    setop["c:Union.union@[0]"]="Union"
    setop["c:SDiff.sdiff@[0]"]="SDiff"
    setop["c:HasCompl.compl@[0]"]="HasCompl"
    intOrder="a:2 c:PartialOrder.toPreorder@[0] c:Int a:2 c:SemilatticeInf.toPartialOrder@[0] c:Int a:2 c:Lattice.toSemilatticeInf@[0] c:Int c:instLatticeInt"
}
function fail(s){if(!bad)bad=s;return ""}
function need(s){if(t[pos++]!=s)fail("type-or-instance")}
function take(s,   a,n,i){n=split(s,a," ");for(i=1;i<=n;i++)need(a[i])}
function bin(a,s,b){
    if(length(a)+length(b)>820)return fail("size")
    return "(" a " " s " " b ")"
}
function both(a,b){
    if(a==b)return fail("reflexive")
    if(a=="false")return "(!" b ")"
    if(b=="false")return "(!" a ")"
    if(a=="true")return b
    if(b=="true")return a
    return bin(bin(a,"==>",b),"&&",bin(b,"==>",a))
}
function variable(   k,s){
    s=t[pos++];k=bound-substr(s,3)
    if(s!~/^v:[0-9]+$/ || k<1 || k>bound || role[k]!="integer")return fail("role")
    return "a" k
}
function subtract(a,b){
    if(!natural)return bin(a,"-",b)
    if(length(a)+length(b)>310)return fail("size")
    return "(" bin(a,"<",b) " ? @N(0) : " bin(a,"-",b) ")"
}
function number(d,    a,b,k,f,cls,n){
    if(d>22 || bad)return fail("depth")
    if(t[pos]~/^v:/)return variable()
    k=t[pos++];f=t[pos++]
    if(k=="a:3" && f=="c:OfNat.ofNat@[0]"){
        need(carrier);n=t[pos++]
        take(natural?"a:1 c:instOfNatNat":"a:1 c:instOfNat");need(n)
        if(n!~/^n:[012]$/)return fail("literal")
        return sortName "(" substr(n,3) ")"
    }
    if(k=="a:4" && (f=="c:Order.succ@[0]" || f=="c:Order.pred@[0]")){
        need(carrier);take(order)
        cls=f=="c:Order.succ@[0]"?"Succ":"Pred"
        need(carrier ".inst" cls "Order")
        a=number(d+1)
        return cls=="Succ"?bin(a,"+",sortName "(1)"):subtract(a,sortName "(1)")
    }
    if(!natural && k=="a:3" && f=="c:Neg.neg@[0]"){
        take("c:Int c:Int.instNegInt")
        return bin("0","-",number(d+1))
    }
    if(k=="a:4" && (f=="c:Max.max@[0]" || f=="c:Min.min@[0]")){
        cls=substr(f,3,3)
        need(carrier);need(natural && cls=="Min"?"c:instMinNat":carrier ".inst" cls)
        a=number(d+1);b=number(d+1)
        if(length(a)+length(b)>240)return fail("size")
        return "(" bin(a,(cls=="Max"?">=":"<="),b) " ? " a " : " b ")"
    }
    cls=substr(f,4,3)
    if(k=="a:6" && cls~/^(Add|Sub|Mul)$/ && f=="c:H" cls ".h" cls "@[0%2C%200%2C%200]"){
        take(carrier " " carrier " " carrier " a:2 c:instH" cls "@[0] " carrier)
        need(natural?"c:inst" cls "Nat":"c:Int.inst" cls)
        a=number(d+1);b=number(d+1)
        if(cls=="Sub")return subtract(a,b)
        return bin(a,(cls=="Add"?"+":"*"),b)
    }
    return fail("integer-operation")
}
function settype(){take("a:1 c:" family "@[0] " carrier)}
function inst(cls,    decision){
    decision=finite && cls~/^(Inter|Union|Insert|SDiff)$/
    if(finite && cls=="SingletonSet")cls="Singleton"
    take((decision?"a:2":"a:1") " c:" family ".inst" cls "@[0] " carrier)
    if(decision)need(natural?"c:instDecidableEqNat":"c:Int.instDecidableEq")
}
function membership(d,x,    a,b,k,f,cls,edge){
    if(d>22 || bad)return fail("depth")
    if(t[pos]~/^v:/){
        k=bound-substr(t[pos++],3)
        if(k<1 || k>bound || role[k]!="set")return fail("role")
        return "contains(s" k ", " x ")"
    }
    k=t[pos++];f=t[pos++]
    if(!finite && k=="a:1" && f=="c:Set.univ@[0]"){need(carrier);return "true"}
    if(k=="a:2" && f=="c:EmptyCollection.emptyCollection@[0]"){
        settype();inst("EmptyCollection");return "false"
    }
    if(k=="a:4" && f=="c:Singleton.singleton@[0%2C%200]"){
        need(carrier);settype();inst("SingletonSet")
        return bin(x,"==",number(d+1))
    }
    if(k=="a:5" && f=="c:Insert.insert@[0%2C%200]"){
        need(carrier);settype();inst("Insert")
        a=number(d+1)
        return bin(bin(x,"==",a),"||",membership(d+1,x))
    }
    if(f in setop){
        cls=setop[f]
        if(finite && cls=="HasCompl")return fail("set-operation")
        if(k!=(cls=="HasCompl"?"a:3":"a:4"))return fail("arity")
        settype();inst(cls)
        a=membership(d+1,x)
        if(cls=="HasCompl")return "(!" a ")"
        b=membership(d+1,x)
        if(cls=="SDiff")b="(!" b ")"
        return bin(a,(cls=="Union"?"||":"&&"),b)
    }
    if(k==(finite?"a:5":"a:4") && (f=="c:" family ".uIcc@[0]" ||
       (!finite && f~/^c:Set\.uIo[oc]@\[0\]$/))){
        need(carrier)
        if(f~/uIcc/)need(natural?"c:Nat.instLattice":"c:instLatticeInt")
        else need(carrier ".instLinearOrder")
        if(finite)need(carrier ".instLocallyFiniteOrder")
        a=number(d+1);b=number(d+1)
        cls=f~/uIcc/?"<=":"<";edge=f~/uIoo/?"<":"<="
        return bin(bin(bin(a,cls,x),"&&",bin(x,edge,b)),"||",bin(bin(b,cls,x),"&&",bin(x,edge,a)))
    }
    if(f!~/^c:(Set|Finset)\.I[coi][coi]@\[0\]$/ || index(f,"c:" family ".")!=1)return fail("set-operation")
    need(carrier);take(order)
    cls=substr(f,5+length(family),2)
    if(finite){
        if(index(cls,"i")){
            if(!natural || k!="a:4" || cls!~/^i[oc]$/)return fail("interval")
            take("a:4 c:LocallyFiniteOrder.toLocallyFiniteOrderBot@[0] c:Nat")
            if(t[pos]=="c:Nat.instPreorder")pos++
            else take("a:2 c:PartialOrder.toPreorder@[0] c:Nat a:2 c:SemilatticeInf.toPartialOrder@[0] c:Nat a:2 c:Lattice.toSemilatticeInf@[0] c:Nat a:2 c:DistribLattice.toLattice@[0] c:Nat a:2 c:instDistribLatticeOfLinearOrder@[0] c:Nat c:Nat.instLinearOrder")
            need("c:Nat.instOrderBot")
        }else if(k!="a:5")return fail("interval")
        need(carrier ".instLocallyFiniteOrder")
    }else if(cls=="ii" || k!=(index(cls,"i")?"a:3":"a:4"))return fail("interval")
    if(substr(cls,1,1)!="i")a=bin(number(d+1),(substr(cls,1,1)=="c"?"<=":"<"),x)
    if(substr(cls,2,1)!="i")b=bin(x,(substr(cls,2,1)=="c"?"<=":"<"),number(d+1))
    return (a&&b)?bin(a,"&&",b):(a?a:b)
}
function disjointOrder(    i,n,steps){
    settype()
    if(finite){
        inst("partialOrder");inst("OrderBot")
        return
    }
    n=split("CompletePartialOrder.toPartialOrder CompleteLattice.toCompletePartialOrder CompleteBooleanAlgebra.toCompleteLattice CompleteAtomicBooleanAlgebra.toCompleteBooleanAlgebra",steps," ")
    for(i=1;i<=n;i++){take("a:2 c:" steps[i] "@[0]");settype()}
    inst("CompleteAtomicBooleanAlgebra")
    n=split("HeytingAlgebra.toOrderBot Order.Frame.toHeytingAlgebra CompleteDistribLattice.toFrame CompleteBooleanAlgebra.toCompleteDistribLattice CompleteAtomicBooleanAlgebra.toCompleteBooleanAlgebra",steps," ")
    for(i=1;i<=n;i++){take("a:2 c:" steps[i] "@[0]");settype()}
    inst("CompleteAtomicBooleanAlgebra")
}
function prop(d,top,    k,f,a,b,x,op,c){
    if(d>22 || bad)return fail("depth")
    k=t[pos++];f=t[pos++]
    if(k=="a:5" && f=="c:Disjoint@[0]"){
        disjointOrder()
        x=top?"item":"j"
        a=membership(d+1,x);b=membership(d+1,x)
        c="(!" bin(a,"&&",b) ")"
        if(top){args=args ", " sortName " item";return c}
        return "(forall (" sortName " j) { " c " })"
    }
    if(k=="a:2" && f=="c:" family ".Nonempty@[0]"){
        need(carrier)
        return "(exists (" sortName " z) { " membership(d+1,"z") " })"
    }
    if(!finite && k=="a:3" && f=="c:Set.OrdConnected@[0]"){
        need(carrier);take(order)
        c=membership(d+1,"z")
        a=c;b=c;gsub(/z/,"x",a);gsub(/z/,"y",b)
        a=bin(bin(a,"&&",b),"&&","((x <= z) && (z <= y))")
        return "(forall (" sortName " x) { (forall (" sortName " y) { (forall (" sortName " z) { " bin(a,"==>",c) " }) }) })"
    }
    if(k=="a:3" && (f=="c:IsMin@[0]" || f=="c:IsMax@[0]")){
        take(natural?"c:Nat c:instLENat":"c:Int c:Int.instLEInt")
        a=number(d+1)
        return "(forall (" sortName " y) { " bin(a,(f=="c:IsMin@[0]"?"<=":">="),"y") " })"
    }
    if(k=="a:1" && f=="c:Not")return "(!" prop(d+1,0) ")"
    if(k=="a:3" && f=="c:Eq@[1]" && t[pos]=="u:0"){
        pos++; k="a:2"; f="c:Iff"
    }
    if(k=="a:2" && f~/^c:(Or|And|Iff)$/){
        a=prop(d+1,0);b=prop(d+1,0)
        if(f=="c:Iff")return both(a,b)
        return bin(a,(f=="c:And"?"&&":"||"),b)
    }
    if(k=="a:5" && f=="c:Membership.mem@[0%2C%200]"){
        need(carrier);settype();inst("Membership")
        a=membership(d+1,"ITEM");x=number(d+1)
        gsub(/ITEM/,x,a)
        if(length(a)>820)return fail("size")
        return a
    }
    if((k=="a:3" && f=="c:Eq@[1]" && t[pos]=="a:1") ||
       (k=="a:4" && f=="c:HasSubset.Subset@[0]")){
        settype()
        if(k=="a:4")inst("HasSubset")
        x=top?"item":"j"
        a=membership(d+1,x);b=membership(d+1,x)
        if(a==b)return fail("reflexive")
        a=(k=="a:4"?bin(a,"==>",b):both(a,b))
        if(top){args=args ", " sortName " item";return a}
        return "(forall (" sortName " j) { " a " })"
    }
    if(k=="a:3" && (f=="c:Eq@[1]" || f=="c:Ne@[1]")){
        need(carrier);op=(f=="c:Eq@[1]"?"==":"!=")
    }else if(k=="a:4" && (f=="c:LT.lt@[0]" || f=="c:LE.le@[0]")){
        need(carrier);need(natural?"c:inst" substr(f,3,2) "Nat":"c:Int.inst" substr(f,3,2) "Int")
        op=f=="c:LT.lt@[0]"?"<":"<="
    }else return fail("proposition")
    a=number(d+1);b=number(d+1)
    return bin(a,op,b)
}
function decode(  hyp,a,goal){
    total=split($5,t," ");pos=1;bound=0;args=""
    while(!bad && t[pos]~/^[phs]:/){
        pos++
        if(t[pos]==carrier){
            pos++;role[++bound]="integer"
            args=args (args?", ":"") sortName " a" bound
        }else if(t[pos]=="a:1" && t[pos+1]=="c:" family "@[0]"){
            settype();role[++bound]="set"
            args=args (args?", ":"") "@Set<" sortName "> s" bound
        }else{
            a=prop(0,0);role[++bound]="proof"
            hyp=hyp?bin(hyp,"&&",a):a
        }
    }
    if(!args)return fail("binder")
    goal=prop(0,1)
    if(pos!=total+1)return fail("trailing")
    return "law math_" id "(" args ")" (hyp?" expects (" hyp ")":"") " proves (" goal ");"
}
{
    if($2!="lean" || NF!=7 || $1!="D1")exit 2
    natural=$3~/^NestedNat\./
    finite=$3~/^Nested(Int|Nat)\.Finset\./
    family=finite?"Finset":"Set"
    carrier=natural?"c:Nat":"c:Int";sortName=natural?"@N":"@Z"
    order=natural?"c:Nat.instPreorder":intOrder
    bad="";key=$3
    if($3~/^IntervalInt\./){
        if($7!="Set." substr($3,13) || $3!~/^IntervalInt\.[A-Za-z0-9_]+$/)bad="signature"
    }else if($3~/^Nested(Nat\.Set|(Nat|Int)\.Finset)\./ && directID~/^Generic(Int|Nat)\.ext_/){
        key=directID
    }else exit 2
    id=key;sub(/\./,"_",id)
    line=bad?"":decode()
    if(length(line)>2000)bad="size"
    if(bad)print key,bad > rejected
    else {
        if(postpone!="" && $3~/^IntervalInt\./ && $5~/c:(Disjoint|Set\.uIo[oc])@/)print key > postpone
        print key "\t" line
    }
}
