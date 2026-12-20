# D1 type of a checked specialization of a Mathlib Set theorem to Int.
BEGIN {
    FS="\t"
    setop["c:Inter.inter@[0]"]="Inter"
    setop["c:Union.union@[0]"]="Union"
    setop["c:SDiff.sdiff@[0]"]="SDiff"
    setop["c:HasCompl.compl@[0]"]="HasCompl"
    order="a:2 c:PartialOrder.toPreorder@[0] c:Int a:2 c:SemilatticeInf.toPartialOrder@[0] c:Int a:2 c:Lattice.toSemilatticeInf@[0] c:Int c:instLatticeInt"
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
    return bin(bin(a,"->",b),"&&",bin(b,"->",a))
}
function variable(   k,s){
    s=t[pos++];k=bound-substr(s,3)
    if(s!~/^v:[0-9]+$/ || k<1 || k>bound || role[k]!="integer")return fail("role")
    return "a" k
}
function number(d,    a,b,k,f,cls,n){
    if(d>22 || bad)return fail("depth")
    if(t[pos]~/^v:/)return variable()
    k=t[pos++];f=t[pos++]
    if(k=="a:3" && f=="c:OfNat.ofNat@[0]"){
        need("c:Int");n=t[pos++]
        take("a:1 c:instOfNat");need(n)
        if(n!~/^n:[012]$/)return fail("literal")
        return "@Z(" substr(n,3) ")"
    }
    if(k=="a:4" && (f=="c:Order.succ@[0]" || f=="c:Order.pred@[0]")){
        need("c:Int");take(order)
        cls=f=="c:Order.succ@[0]"?"Succ":"Pred"
        need("c:Int.inst" cls "Order")
        return bin(number(d+1),(cls=="Succ"?"+":"-"),"@Z(1)")
    }
    if(k=="a:3" && f=="c:Neg.neg@[0]"){
        take("c:Int c:Int.instNegInt")
        return bin("0","-",number(d+1))
    }
    if(k=="a:4" && (f=="c:Max.max@[0]" || f=="c:Min.min@[0]")){
        cls=substr(f,3,3)
        need("c:Int");need("c:Int.inst" cls)
        a=number(d+1);b=number(d+1)
        if(length(a)+length(b)>240)return fail("size")
        return "(" bin(a,(cls=="Max"?">=":"<="),b) " ? " a " : " b ")"
    }
    cls=substr(f,4,3)
    if(k=="a:6" && cls~/^(Add|Sub|Mul)$/ && f=="c:H" cls ".h" cls "@[0%2C%200%2C%200]"){
        take("c:Int c:Int c:Int a:2 c:instH" cls "@[0] c:Int c:Int.inst" cls)
        a=number(d+1);b=number(d+1)
        return bin(a,(cls=="Add"?"+":(cls=="Sub"?"-":"*")),b)
    }
    return fail("integer-operation")
}
function settype(){take("a:1 c:Set@[0] c:Int")}
function inst(cls){take("a:1 c:Set.inst" cls "@[0] c:Int")}
function membership(d,x,    a,b,k,f,cls){
    if(d>22 || bad)return fail("depth")
    k=t[pos++];f=t[pos++]
    if(k=="a:1" && f=="c:Set.univ@[0]"){need("c:Int");return "true"}
    if(k=="a:2" && f=="c:EmptyCollection.emptyCollection@[0]"){
        settype();inst("EmptyCollection");return "false"
    }
    if(k=="a:4" && f=="c:Singleton.singleton@[0%2C%200]"){
        need("c:Int");settype();inst("SingletonSet")
        return bin(x,"==",number(d+1))
    }
    if(k=="a:5" && f=="c:Insert.insert@[0%2C%200]"){
        need("c:Int");settype();inst("Insert")
        a=number(d+1)
        return bin(bin(x,"==",a),"||",membership(d+1,x))
    }
    if(f in setop){
        cls=setop[f]
        if(k!=(cls=="HasCompl"?"a:3":"a:4"))return fail("arity")
        settype();inst(cls)
        a=membership(d+1,x)
        if(cls=="HasCompl")return "(!" a ")"
        b=membership(d+1,x)
        if(cls=="SDiff")b="(!" b ")"
        return bin(a,(cls=="Union"?"||":"&&"),b)
    }
    if(k=="a:4" && f=="c:Set.uIcc@[0]"){
        take("c:Int c:instLatticeInt")
        a=number(d+1);b=number(d+1)
        return bin(bin(bin(a,"<=",x),"&&",bin(x,"<=",b)),"||",bin(bin(b,"<=",x),"&&",bin(x,"<=",a)))
    }
    if(f!~/^c:Set\.I[coi][coi]@\[0\]$/)return fail("set-operation")
    need("c:Int");take(order)
    cls=substr(f,8,2)
    if(cls=="ii" || k!=(index(cls,"i")?"a:3":"a:4"))return fail("interval")
    if(substr(cls,1,1)!="i")a=bin(number(d+1),(substr(cls,1,1)=="c"?"<=":"<"),x)
    if(substr(cls,2,1)!="i")b=bin(x,(substr(cls,2,1)=="c"?"<=":"<"),number(d+1))
    return (a&&b)?bin(a,"&&",b):(a?a:b)
}
function prop(d,top,    k,f,a,b,x,op,c){
    if(d>22 || bad)return fail("depth")
    k=t[pos++];f=t[pos++]
    if(k=="a:2" && f=="c:Set.Nonempty@[0]"){
        need("c:Int")
        return "(exists (@Z z) { " membership(d+1,"z") " })"
    }
    if(k=="a:3" && f=="c:Set.OrdConnected@[0]"){
        need("c:Int");take(order)
        c=membership(d+1,"z")
        a=c;b=c;gsub(/z/,"x",a);gsub(/z/,"y",b)
        a=bin(bin(a,"&&",b),"&&","((x <= z) && (z <= y))")
        return "(forall (@Z x) { (forall (@Z y) { (forall (@Z z) { " bin(a,"->",c) " }) }) })"
    }
    if(k=="a:3" && (f=="c:IsMin@[0]" || f=="c:IsMax@[0]")){
        take("c:Int c:Int.instLEInt")
        a=number(d+1)
        return "(forall (@Z y) { " bin(a,(f=="c:IsMin@[0]"?"<=":">="),"y") " })"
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
        need("c:Int");settype();inst("Membership")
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
        a=(k=="a:4"?bin(a,"->",b):both(a,b))
        if(top){args=args ", @Z item";return a}
        return "(forall (@Z j) { " a " })"
    }
    if(k=="a:3" && (f=="c:Eq@[1]" || f=="c:Ne@[1]")){
        need("c:Int");op=(f=="c:Eq@[1]"?"==":"!=")
    }else if(k=="a:4" && (f=="c:LT.lt@[0]" || f=="c:LE.le@[0]")){
        need("c:Int");need("c:Int.inst" substr(f,3,2) "Int")
        op=f=="c:LT.lt@[0]"?"<":"<="
    }else return fail("proposition")
    a=number(d+1);b=number(d+1)
    return bin(a,op,b)
}
function decode(  hyp,a,goal){
    total=split($5,t," ");pos=1;bound=0;args=""
    while(!bad && t[pos]~/^[phs]:/){
        pos++
        if(t[pos]=="c:Int"){
            pos++;role[++bound]="integer"
            args=args (args?", ":"") "@Z a" bound
        }else{
            a=prop(0,0);role[++bound]="proof"
            hyp=hyp?bin(hyp,"&&",a):a
        }
    }
    if(!args)return fail("binder")
    goal=prop(0,1)
    if(pos!=total+1)return fail("trailing")
    return "law math_IntervalInt_" id "(" args ")" (hyp?" expects (" hyp ")":"") " proves (" goal ");"
}
{
    if($2!="lean" || $3!~/^IntervalInt\./ || NF!=7 || $1!="D1") exit 2
    id=substr($3,13);bad=""
    if($7!="Set." id || id!~/^[A-Za-z0-9_]+$/)bad="signature"
    line=bad?"":decode()
    if(length(line)>2000)bad="size"
    if(bad)print $3,bad > rejected
    else print $3 "\t" line
}
