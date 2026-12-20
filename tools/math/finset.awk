# Decode polymorphic Finset statements at the mathematical integer carrier.
# A set term is a predicate template in X. Only top-level positive conclusions
# may move a universal point out to the law parameter list.
BEGIN {
    FS="\t"
    op["Union.union"]="Union"
    op["Inter.inter"]="Inter"
    op["SDiff.sdiff"]="SDiff"
}
function fail(s){ if(!bad) bad=s; return "" }
function need(x){ if(t[pos++]!=x) fail("type-or-instance") }
function atvar(v){ return "v:" (bound-v) }
function typeSlot(tok,    k){
    if(tok!~/^v:(0|[1-9][0-9]*)$/)return 0
    k=bound-substr(tok,3)
    return k>0 && k<=bound && role[k]=="T"
}
function carrier(){
    if(lattice)need("c:Int")
    else if(typeSlot(t[pos]))pos++
    else fail("type-or-instance")
}
function projection(s){need("a:2");need("c:" s lo);settype()}
function latticeOp(f,arity,d,   cls,side,a,b,extra){
    if(arity=="a:3" && f=="c:HNot.hnot" lo){
        settype()
        projection("BiheytingAlgebra.toHNot")
        projection("CompletelyDistribLattice.toBiheytingAlgebra")
        projection("CompleteAtomicBooleanAlgebra.toCompletelyDistribLattice")
        inst("CompleteAtomicBooleanAlgebra",0)
        return "(!" setexpr(d+1) ")"
    }
    extra=arity=="a:5" && (f=="c:bihimp" lo || f=="c:symmDiff" lo)
    if(extra || (arity=="a:4" && (f=="c:Min.min" lo || f=="c:Max.max" lo))){
        cls=extra?(f=="c:bihimp" lo?"Min":"Max"):substr(f,3,3)
        side=cls=="Min"?"Inf":"Sup"
        settype()
        projection("Semilattice" side ".to" cls)
        projection("Lattice.toSemilattice" side)
        projection("ConditionallyCompleteLattice.toLattice")
        projection("CompleteLattice.toConditionallyCompleteLattice")
        projection("CompleteBooleanAlgebra.toCompleteLattice")
        projection("CompleteAtomicBooleanAlgebra.toCompleteBooleanAlgebra")
        inst("CompleteAtomicBooleanAlgebra",0)
        if(extra){
            if(cls=="Min"){
                projection("BooleanAlgebra.toHImp");inst("BooleanAlgebra",0)
            }else inst("SDiff",0)
        }
        a=setexpr(d+1);b=setexpr(d+1)
        if(extra)return bin(a,(cls=="Min"?"==":"!="),b)
        return bin(a,(cls=="Min"?"&&":"||"),b)
    }
    if(arity=="a:2" && (f=="c:Top.top" lo || f=="c:Bot.bot" lo)){
        settype();projection("BooleanAlgebra.to" substr(f,3,3))
        inst("BooleanAlgebra",0)
        return f=="c:Top.top" lo?"true":"false"
    }
    if(arity=="a:4" && f=="c:HImp.himp" lo){
        settype();projection("BooleanAlgebra.toHImp");inst("BooleanAlgebra",0)
        a=setexpr(d+1);b=setexpr(d+1)
        return bin("(!" a ")","||",b)
    }
    return fail("set-operation")
}
function decision(){ if(!dec) fail("no-decision"); need(atvar(dec)) }
function settype(){ need("a:1"); need("c:" family lo); carrier() }
function inst(name,eq){
    if(family=="Set") eq=0
    need(eq?"a:2":"a:1")
    need("c:" family ".inst" name lo); carrier()
    if(eq) decision()
}
function bin(a,s,b){
    if(length(a)+length(b)>820) return fail("size")
    if(s=="->" && (a=="false" || b=="false"))return "((!" a ") || " b ")"
    # A bare name after the implication is parsed as C++ member access.
    if(s=="->" && (b=="true" || b~/^contains\(/))b="(" b ")"
    return "(" a " " s " " b ")"
}
function iff(a,b){
    if(a==b)return fail("reflexive")
    # Avoid C++ member-access parsing when a predicate is next to the arrow.
    if(lattice && (a=="true" || b=="true" || a~/^contains\(/ || b~/^contains\(/))
        return bin(bin("(!" a ")","||",b),"&&",bin("(!" b ")","||",a))
    return bin(bin(a,"->",b),"&&",bin(b,"->",a))
}
function point(a,x){
    if(length(a)>1000 || length(x)>500 || index(x,"&"))return fail("size")
    gsub(/X/,x,a)
    if(length(a)>1000)return fail("size")
    return a
}
function lookup(m,x,   j){
    if((j=index(m,":")))return lookup(substr(m,1,j-1),lookup(substr(m,j+1),x))
    if(length(x)>310)return fail("size")
    return "(contains(" m ", " x ") ? at(" m ", " x ") : " (identityDefault?x:"@Z(0)") ")"
}
function binaryValue(m,x,y,    a){
    if(length(x)+length(y)>140)return fail("size")
    a="at(" m ", " x ")"
    return "((contains(" m ", " x ") && contains(" a ", " y ")) ? at(" a ", " y ") : @Z(0))"
}
function value(kind,depth,   idx,s,m){
    if(bad || depth>12)return fail("depth")
    s=t[pos++]
    if(functions && kind=="m" && s=="a:5"){
        need("c:Function.comp@[1%2C%201%2C%201]")
        carrier();carrier();carrier()
        m=value("m",depth+1)
        return m ":" value("m",depth+1)
    }
    if(functions && kind=="e" && s=="a:2"){
        m=value("b",depth+1);s=value("e",depth+1)
        return binaryValue(m,s,value("e",depth+1))
    }
    if(s=="a:1" && kind=="e" && functions){
        m=value("m",depth+1)
        return lookup(m,value("e",depth+1))
    }
    if(s!~/^v:[0-9]+$/) return fail("variable")
    idx=bound-substr(s,3)
    if(idx<1 || idx>bound || role[idx]!=kind) return fail("role")
    if(idx==lambdaSlot && kind=="e")return "placeholder"
    return kind idx
}
# Finset operands contain no binders. Compare their complete input trees
# using binder levels, before lowering cons and insert to the same predicate.
function operands(start,    i,key){
    for(i=start;i<pos;i++)
        key=key " " (t[i]~/^v:/ ? "level:" (bound-substr(t[i],3)) : t[i])
    return key
}
function evidence(expected,   s,idx){
    s=t[pos++]
    if(s!~/^v:(0|[1-9][0-9]*)$/)return fail("proof")
    idx=bound-substr(s,3)
    if(idx<1 || idx>bound || role[idx]!="P" || premise[idx]!=expected)return fail("proof")
}
function setexpr(d,  a,b,s,f,x,name,guard,start,y) {
    if(bad || d>22) return fail("depth")
    if(t[pos]~/^v:/) return "contains(" value("s") ", X)"
    s=t[pos++]; f=t[pos++]
    if(functions && s=="a:1" && f~/^v:/){
        pos--;name=value("r");x=value("e")
        if(length(x)>260)return fail("size")
        return "(contains(" name ", " x ") && contains(at(" name ", " x "), X))"
    }
    if(functions && s=="a:3" && f=="c:Set.range@[0%2C%201]"){
        carrier();carrier();name=value("m")
        x="pre" ++fresh
        return "(exists (@Z " x ") { " bin(lookup(name,x),"==","X") " })"
    }
    if(functions && ((family=="Set" && s=="a:6" && f=="c:Set.image2@[0%2C%200%2C%200]") ||
       (family=="Finset" && s=="a:7" && f=="c:Finset.image₂@[0%2C%200%2C%200]"))){
        carrier();carrier();carrier()
        if(family=="Finset")decision()
        name=value("b")
        a=setexpr(d+1);b=setexpr(d+1)
        x="pre" ++fresh;y="pre" ++fresh
        guard=bin(point(a,x),"&&",point(b,y))
        a=bin(guard,"&&",bin(binaryValue(name,x,y),"==","X"))
        return "(exists (@Z " x ") { (exists (@Z " y ") { " a " }) })"
    }
    if(functions && s=="a:3" && (f=="c:Set.iUnion@[0%2C%201]" || f=="c:Set.iInter@[0%2C%201]")){
        carrier();carrier()
        x="e" (bound+1)
        if(t[pos]~/^l:/){
            pos++;carrier();role[++bound]="e"
            a=setexpr(d+1);bound--
        }else{
            name=value("r")
            a="(contains(" name ", " x ") && contains(at(" name ", " x "), X))"
        }
        return "(" (f=="c:Set.iUnion@[0%2C%201]"?"exists":"forall") " (@Z " x ") { " a " })"
    }
    if(functions && ((family=="Set" && s=="a:4" && (f=="c:Set.preimage" two || f=="c:Set.image" two)) ||
       (family=="Finset" && s=="a:5" && f=="c:Finset.image" two))){
        carrier();carrier()
        if(family=="Finset")decision()
        name=value("m");a=setexpr(d+1)
        if(f=="c:Set.preimage" two)return point(a,lookup(name,"X"))
        x="pre" ++fresh
        b=bin(point(a,x),"&&",bin(lookup(name,x),"==","X"))
        return "(exists (@Z " x ") { " b " })"
    }
    if(functions && s=="a:2" && f=="c:setOf" lo){
        carrier()
        if(t[pos]~/^v:/)return "contains(" value("q") ", X)"
        if(lambdaSlot || t[pos++]!~/^l:/)return fail("predicate")
        carrier();lambdaSlot=++bound;role[bound]="e"
        a=prop(d+1,0);bound--;lambdaSlot=0
        if(a~/forall|exists/)return fail("nested-predicate")
        gsub(/placeholder/,"X",a)
        return a
    }
    if(family=="Set" && s=="a:1" && f=="c:Set.univ" lo) {
        carrier(); return "true"
    }
    if(family=="Set" && s=="a:3" && f=="c:HasCompl.compl" lo) {
        settype(); inst("HasCompl",0)
        return "(!" setexpr(d+1) ")"
    }
    if(s=="a:2" && f=="c:EmptyCollection.emptyCollection" lo) {
        settype(); inst("EmptyCollection",0); return "false"
    }
    if(family=="Finset" && s=="a:4" && f=="c:Finset.cons" lo){
        carrier();x=value("e");start=pos;a=setexpr(d+1)
        evidence("not mem " x operands(start))
        return bin(bin("X","==",x),"||",a)
    }
    if(family=="Finset" && s=="a:4" && f=="c:Finset.disjUnion" lo){
        carrier();start=pos;a=setexpr(d+1);b=setexpr(d+1)
        evidence("disjoint" operands(start))
        return bin(a,"||",b)
    }
    if(family=="Finset" && s=="a:4" && f=="c:Finset.erase" lo) {
        carrier(); decision()
        a=setexpr(d+1); x=value("e")
        return bin(a,"&&",bin("X","!=",x))
    }
    if(s=="a:4" && f=="c:Singleton.singleton" two) {
        carrier(); settype(); inst(family=="Set"?"SingletonSet":"Singleton",0)
        return bin("X","==",value("e"))
    }
    if(s=="a:5" && f=="c:Insert.insert" two) {
        carrier(); settype(); inst("Insert",1)
        x=value("e"); a=setexpr(d+1)
        return bin(bin("X","==",x),"||",a)
    }
    if(family=="Set" && s=="a:4" && f=="c:Set.ite" lo){
        carrier();guard=setexpr(d+1);a=setexpr(d+1);b=setexpr(d+1)
        return bin(bin(a,"&&",guard),"||",bin(b,"&&","(!" guard ")"))
    }
    if(!lattice && s=="a:5" && f=="c:symmDiff" lo){
        settype()
        projection("SemilatticeSup.toMax")
        projection("Lattice.toSemilatticeSup")
        if(family=="Finset")inst("Lattice",1)
        else{
            projection("GeneralizedCoheytingAlgebra.toLattice")
            projection("CoheytingAlgebra.toGeneralizedCoheytingAlgebra")
            projection("BiheytingAlgebra.toCoheytingAlgebra")
            projection("BooleanAlgebra.toBiheytingAlgebra")
            inst("BooleanAlgebra",0)
        }
        inst("SDiff",1)
        a=setexpr(d+1);b=setexpr(d+1)
        return bin(a,"!=",b)
    }
    for(name in op) if(s=="a:4" && f=="c:" name lo) {
        settype(); inst(op[name],1)
        a=setexpr(d+1); b=setexpr(d+1)
        if(f=="c:SDiff.sdiff" lo) b="(!" b ")"
        return bin(a,(f=="c:Union.union" lo?"||":"&&"),b)
    }
    return lattice?latticeOp(f,s,d):fail("set-operation")
}
function setOrder(){
    projection("SemilatticeInf.toPartialOrder")
    projection("Lattice.toSemilatticeInf")
    projection("DistribLattice.toLattice")
    inst("DistribLattice",0)
}
function completeOrder(    order){
    order=t[pos+1]=="c:CompleteSemilatticeInf.toPartialOrder" lo?"CompleteSemilatticeInf":"CompletePartialOrder"
    projection(order ".toPartialOrder")
    projection("CompleteLattice.to" order)
    projection("CompleteBooleanAlgebra.toCompleteLattice")
    projection("CompleteAtomicBooleanAlgebra.toCompleteBooleanAlgebra")
    inst("CompleteAtomicBooleanAlgebra",0)
}
function disjointOrder(){
    settype()
    if(family=="Finset"){
        need("a:1");need("c:Finset.partialOrder" lo);carrier()
        inst("OrderBot",0)
    }else if(lattice){
        completeOrder()
        completeBot()
    }else{
        setOrder()
        need("a:3");need("c:BoundedOrder.toOrderBot" lo);settype()
        projection("Preorder.toLE")
        projection("PartialOrder.toPreorder")
        setOrder()
        inst("BoundedOrder",0)
    }
}
function completeBot(){
    projection("HeytingAlgebra.toOrderBot")
    projection("Order.Frame.toHeytingAlgebra")
    projection("CompleteDistribLattice.toFrame")
    projection("CompleteBooleanAlgebra.toCompleteDistribLattice")
    projection("CompleteAtomicBooleanAlgebra.toCompleteBooleanAlgebra")
    inst("CompleteAtomicBooleanAlgebra",0)
}
function every(a){return "(forall (@Z k) { " point(a,"k") " })"}
function pointwise(a,top){
    if(!top)return every(a)
    args=args ", @Z item"
    return point(a,"item")
}
function setRelation(f,d,top,   m,n,a,b,x,y,agree,inject,onto,maps) {
    carrier();carrier();m=value("m")
    if(f=="EqOn" || f=="LeftInvOn" || f=="RightInvOn"){
        n=value("m");a=setexpr(d+1)
        if(f=="EqOn")agree=bin(lookup(m,"X"),"==",lookup(n,"X"))
        else if(f=="LeftInvOn")agree=bin(lookup(m,lookup(n,"X")),"==","X")
        else agree=bin(lookup(n,lookup(m,"X")),"==","X")
        return pointwise(bin("(!" a ")","||",agree),top)
    }
    a=setexpr(d+1)
    if(f=="InjOn" || f=="BijOn"){
        x="arg" ++fresh;y="arg" ++fresh
        agree=bin(lookup(m,x),"==",lookup(m,y))
        inject=bin(bin(point(a,x),"&&",point(a,y)),"&&",agree)
        inject=bin(inject,"->",bin(x,"==",y))
        inject="(forall (@Z " x ") { (forall (@Z " y ") { " inject " }) })"
        if(f=="InjOn")return inject
    }
    b=setexpr(d+1)
    if(f=="MapsTo" || f=="BijOn"){
        maps=bin("(!" a ")","||",point(b,lookup(m,"X")))
        if(f=="MapsTo")return pointwise(maps,top)
    }
    x="pre" ++fresh
    onto=bin(point(a,x),"&&",bin(lookup(m,x),"==","X"))
    onto=bin("(!" b ")","||","(exists (@Z " x ") { " onto " })")
    if(f=="SurjOn")return pointwise(onto,top)
    return bin(every(maps),"&&",bin(inject,"&&",every(onto)))
}
# A finite map extended by a constant is never globally injective or
# surjective on Int. In this fragment extend each map by the identity
# throughout the declaration, including compound terms and hypotheses.
function globalRelation(f,   m,x,y,one,onto) {
    carrier();carrier();m=value("m")
    x="arg" ++fresh;y="arg" ++fresh
    one=bin(bin(lookup(m,x),"==",lookup(m,y)),"->",bin(x,"==",y))
    one="(forall (@Z " x ") { (forall (@Z " y ") { " one " }) })"
    onto="(forall (@Z " y ") { (exists (@Z " x ") { " bin(lookup(m,x),"==",y) " }) })"
    if(f=="c:Function.Injective@[1%2C%201]")return one
    if(f=="c:Function.Surjective@[1%2C%201]")return onto
    return bin(one,"&&",onto)
}
function prop(d,top,    s,f,a,b,x,eq,le,start,key) {
    atom[d]=""
    if(bad || d>18) return fail("depth")
    if(t[pos]~/^[phs]:/){
        pos++
        if(!lattice && typeSlot(t[pos])){
            carrier();role[++bound]="e"
            x="e" bound
            a=prop(d+1,0);bound--
            return "(forall (@Z " x ") { " a " })"
        }
        a=prop(d+1,0);role[++bound]="P";premise[bound]=atom[d+1]
        b=prop(d+1,0);bound--
        return bin("(!" a ")","||",b)
    }
    s=t[pos++];f=t[pos++]
    if(functions && s=="a:1" && f~/^v:/){
        pos--;a=value("q")
        return "contains(" a ", " value("e") ")"
    }
    if(identityDefault && s=="a:3" && f~/^c:Function\.(Injective|Surjective|Bijective)@\[1%2C%201\]$/)
        return globalRelation(f)
    if(functions && f~/^c:Set\.(MapsTo|InjOn|SurjOn|BijOn|EqOn|LeftInvOn|RightInvOn)@/){
        x=substr(f,7,index(f,"@")-7)
        if(f!="c:Set." x two || s!=(x=="InjOn"?"a:4":"a:5"))return fail("map-signature")
        return setRelation(x,d,top)
    }
    # Exists repeats the carrier in its lambda. A witness of type Set
    # could be infinite, so only quantify over the carrier here.
    if(s=="a:2" && f=="c:Exists" hi){
        carrier()
        if(t[pos++]!~/^l:/)return fail("lambda")
        carrier()
        role[++bound]="e";x="e" bound
        a=prop(d+1,0);bound--
        return "(exists (@Z " x ") { " a " })"
    }
    if(s=="a:1" && f=="c:Not"){
        a=prop(d+1,0);atom[d]="not " atom[d+1]
        return "(!" a ")"
    }
    if(s=="a:3" && f=="c:Eq@[1]" && t[pos]=="u:0"){
        pos++; s="a:2"; f="c:Iff"
    }
    if(s=="a:2" && (f=="c:Or" || f=="c:And" || f=="c:Iff")){
        a=prop(d+1,0);b=prop(d+1,0)
        if(f=="c:Iff") return iff(a,b)
        return bin(a,(f=="c:And"?"&&":"||"),b)
    }
    if(lattice && s=="a:3" && (f=="c:IsMin" lo || f=="c:IsMax" lo)){
        late=1
        settype();inst("LE",0)
        a=setexpr(d+1)
        return pointwise(f=="c:IsMin" lo?"(!" a ")":a,top)
    }
    if(family=="Set" && s=="a:4" && (f=="c:IsAtom" lo || f=="c:IsCoatom" lo)){
        settype();projection("PartialOrder.toPreorder");completeOrder()
        if(f=="c:IsAtom" lo)completeBot()
        else inst("OrderTop",0)
        a=setexpr(d+1)
        return "(exists (@Z pivot) { " every(iff(a,(f=="c:IsAtom" lo?"(X == pivot)":"(X != pivot)"))) " })"
    }
    if(family=="Set" && s=="a:4" && (f=="c:CovBy" lo || f=="c:WCovBy" lo)){
        settype()
        if(f=="c:CovBy" lo)projection("Preorder.toLT")
        projection("PartialOrder.toPreorder")
        if(lattice)completeOrder()
        else{
            projection("SemilatticeInf.toPartialOrder")
            projection("Lattice.toSemilatticeInf")
            projection("GeneralizedCoheytingAlgebra.toLattice")
            projection("CoheytingAlgebra.toGeneralizedCoheytingAlgebra")
            projection("BiheytingAlgebra.toCoheytingAlgebra")
            projection("BooleanAlgebra.toBiheytingAlgebra")
            inst("BooleanAlgebra",0)
        }
        a=setexpr(d+1);b=setexpr(d+1)
        x=every(iff(bin("(X == pivot)","||",a),b))
        x="(exists (@Z pivot) { " bin("(!" point(a,"pivot") ")","&&",x) " })"
        return f=="c:CovBy" lo?x:bin(every(iff(a,b)),"||",x)
    }
    if(lattice && s=="a:5" && f=="c:Codisjoint" lo){
        settype();completeOrder();inst("OrderTop",0)
        a=setexpr(d+1);b=setexpr(d+1);a=bin(a,"||",b)
        if(!top)return every(a)
        args=args ", @Z item";return point(a,"item")
    }
    if(s=="a:5" && f=="c:Disjoint" lo){
        disjointOrder();start=pos
        a=setexpr(d+1);b=setexpr(d+1)
        if(family=="Finset")atom[d]="disjoint" operands(start)
        a="(!" bin(a,"&&",b) ")"
        if(!top)return every(a)
        args=args ", @Z item";return point(a,"item")
    }
    if(s=="a:2" && f=="c:" family ".Nonempty" lo){
        carrier()
        return "(!" every("(!" setexpr(d+1) ")") ")"
    }
    if(s=="a:2" && (f=="c:" family ".Nontrivial" lo || (family=="Set" && f=="c:Set.Subsingleton" lo))){
        carrier();a=setexpr(d+1)
        b=bin(point(a,"i"),"&&",point(a,"j"))
        if(f=="c:" family ".Nontrivial" lo)
            return "(exists (@Z i) { (exists (@Z j) { " bin(b,"&&","(i != j)") " }) })"
        return "(forall (@Z i) { (forall (@Z j) { " bin(b,"->","(i == j)") " }) })"
    }
    if(s=="a:4" && (f=="c:HasSSubset.SSubset" lo || (lattice && f=="c:LT.lt" lo))){
        settype()
        if(f=="c:LT.lt" lo){
            projection("Preorder.toLT");projection("PartialOrder.toPreorder");completeOrder()
        }else inst("HasSSubset",0)
        a=setexpr(d+1);b=setexpr(d+1)
        if(a==b)return fail("reflexive")
        return bin(every(bin("(!" a ")","||",b)),"&&","(!" every(bin("(!" b ")","||",a)) ")")
    }
    if(s=="a:5" && f=="c:Membership.mem" two) {
        carrier(); settype(); inst("Membership",0)
        start=pos;a=setexpr(d+1)
        if(family=="Finset")key=operands(start)
        x=value("e")
        if(family=="Finset")atom[d]="mem " x key
        return point(a,x)
    }
    eq=(s=="a:3" && f=="c:Eq" hi)
    if((eq || (s=="a:3" && f=="c:Ne" hi)) && typeSlot(t[pos])){
        carrier();a=value("e");b=value("e")
        return bin(a,eq?"==":"!=",b)
    }
    if(s=="a:3" && f=="c:Ne" hi && t[pos]=="a:1"){
        settype();a=setexpr(d+1);b=setexpr(d+1)
        return "(!" every(iff(a,b)) ")"
    }
    le=lattice && s=="a:4" && f=="c:LE.le" lo
    if(eq || le || (s=="a:4" && f=="c:HasSubset.Subset" lo)){
        settype()
        if(!eq) inst(le?"LE":"HasSubset",0)
        a=setexpr(d+1); b=setexpr(d+1)
        if(a==b) return fail("reflexive")
        x=top?"item":"k"
        a=point(a,x); b=point(b,x)
        a=eq?iff(a,b):bin("(!" a ")","||",b)
        if(top) {args=args ", @Z item"; return a}
        return "(forall (@Z k) { " a " })"
    }
    return fail("proposition")
}
function setLevels(first,   levels,name,x,i,j,n,k,p,level,tail,result){
    levels[first]=0
    while(t[pos]~/^[phs]:/ && t[pos+1]~/^u:[a-zA-Z_][a-zA-Z0-9_]*(\+1)?$/){
        name=substr(t[pos+1],3)
        level=sub(/\+1$/,"",name)?0:1
        if(name in levels && levels[name]!=level)return 0
        levels[name]=level
        pos+=2;role[++bound]="T"
    }
    for(i=pos;i<=total;i++){
        if(t[i]!~/^c:/ || !(j=index(t[i],"@[")))continue
        if(substr(t[i],length(t[i]))!="]")return 0
        tail=substr(t[i],j+2,length(t[i])-j-2)
        n=split(tail,p,/%2C%20/);result=""
        for(k=1;k<=n;k++){
            name=p[k];x=sub(/\+1$/,"",name)
            if(name in levels)level=levels[name]+x
            else if(name~/^[01]$/)level=name+x
            else break
            result=result (k==1?"":"%2C%20") level
        }
        if(k>n)t[i]=substr(t[i],1,j-1) "@[" result "]"
    }
    return 1
}
# Slot offsets are measured before entering the two arrow binders.
function arrowSlot(tok,shift){
    return tok~/^v:[1-9][0-9]*$/ && substr(tok,3)>=shift && typeSlot("v:" (substr(tok,3)-shift))
}
function decode(  u,kind,hyp,goal,a,v,i,j,level,head){
    if(length($5)>32768)return fail("size")
    total=split($5,t," ")
    functions=!lattice && (family=="Set" || $5~/c:Finset\.image(₂)?@/)
    if(family=="Finset" && (functions || $5~/c:Finset\.Nontrivial@/))late=1
    identityDefault=functions && $5~/c:Function\.(Injective|Surjective|Bijective)@/
    lambdaSlot=fresh=0
    if(lattice){
        if($7!=id)return fail("origin")
        u="0"
    }else{
        if(t[1]!~/^[phs]:/ || t[2]!~/^u:[a-zA-Z0-9_]+\+1$/)return fail("domain")
        u=substr(t[2],3,length(t[2])-4)
    }
    lo="@[" u "]";hi="@[" u "+1]";two="@[" u "%2C%20" u "]"
    pos=3;bound=1;role[1]="T";dec=0;hyp="";args=""
    if(lattice){hi="@[1]";pos=1;bound=0}
    # Specialize Type u and Sort v binders at Int. The corresponding
    # universe levels must be 0 and 1, respectively. Keep the term slots.
    if(functions){
        if(!setLevels(u))return fail("universe")
        lo="@[0]";hi="@[1]";two="@[0%2C%200]"
    }
    while(!bad && t[pos]~/^[phsj]:/){
        kind=t[pos++]
        if(kind~/^j:/) {
            if(lattice || dec) return fail("instance")
            need("a:1");need("c:DecidableEq" hi);carrier()
            dec=++bound;role[bound]="D";continue
        }
        # Both sorts are closed after specializing the carrier. Moving
        # them before expects does not change the original binder levels.
        if(functions && t[pos]~/^p:/ && typeSlot(t[pos+1]) &&
           t[pos+2]=="a:1" && t[pos+3]=="c:Set" lo && arrowSlot(t[pos+4],1)){
            pos+=5;role[++bound]="r"
            args=args (args?", ":"") "@Map<@Z,@Set<@Z>> r" bound
        }else if(functions && t[pos]~/^p:/ && typeSlot(t[pos+1]) &&
                 t[pos+2]~/^p:/ && arrowSlot(t[pos+3],1) && arrowSlot(t[pos+4],2)){
            pos+=5;role[++bound]="b"
            args=args (args?", ":"") "@Map<@Z,@Map<@Z,@Z>> b" bound
        }else if(functions && t[pos]~/^p:/ && typeSlot(t[pos+1]) &&
           (t[pos+2]=="u:0" || arrowSlot(t[pos+2],1))){
            pos++;carrier();role[++bound]="P"
            if(t[pos]=="u:0"){pos++;role[bound]="q"}
            else{carrier();role[bound]="m"}
            args=args (args?", ":"") (role[bound]=="q"?"@Set<@Z> q":"@Map<@Z,@Z> m") bound
        }else if((!lattice && typeSlot(t[pos])) || (t[pos]=="a:1" && t[pos+1]=="c:" family lo)) {
            if(typeSlot(t[pos])) { carrier();kind="e" }
            else { settype();kind="s" }
            role[++bound]=kind
            args=args (args?", ":"") (kind=="e"?"@Z ":"@Set<@Z> ") kind bound
        } else {
            a=prop(0,0)
            hyp=hyp?bin(hyp,"&&",a):a
            role[++bound]="P";premise[bound]=atom[0]
        }
    }
    if(!args) return fail("binder")
    goal=prop(0,1)
    if(pos!=total+1) return fail("trailing")
    return "law math_" path[1] "_" id "(" args ")" (hyp?" expects (" hyp ")":"") " proves (" goal ");"
}
{
    if($1=="D1" && NF==7 && $2=="lean" && $3~/^GenericSet\./ && $3!~/^GenericSet\.[A-Za-z0-9_]+$/){
        print $3,"signature" > rejected
        next
    }
    if($2!="lean" || $3!~/^(Finset|Set|GenericSet)\.[A-Za-z0-9_]+$/ || NF!=7 || $1!="D1") exit 2
    split($3,path,".");family=path[1];id=path[2];bad="";late=0
    lattice=family=="GenericSet"
    if(lattice)family="Set"
    line=decode()
    if(length(line)>2000)bad="size"
    if(bad) print $3,bad > rejected
    else {
        if(late && postpone!="")print $3 > postpone
        print $3 "\t" line
    }
}
