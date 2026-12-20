# D1 environment records -> restricted first-order prefix trees.
# Only fully applied operators at concrete, whitelisted instances survive.
BEGIN {
    FS="\t"
    nat="i:Corelib.Init.Datatypes.nat:0"
    ztype="i:Corelib.Numbers.BinNums.Z:0"
    comparison="i:Corelib.Init.Datatypes.comparison:0"
    ordering["c:Ordering.eq"]=ordering["k:Corelib.Init.Datatypes.comparison:0:1"]="cmpEq"
    ordering["c:Ordering.lt"]=ordering["k:Corelib.Init.Datatypes.comparison:0:2"]="cmpLt"
    ordering["c:Ordering.gt"]=ordering["k:Corelib.Init.Datatypes.comparison:0:3"]="cmpGt"
    unary["c:Ordering.swap"]=unary["c:Corelib.Init.Datatypes.CompOpp"]="swapCmp"
    numbers="Corelib.Numbers.BinNums."
    posType="i:" numbers "positive:0"
    binType="i:" numbers "N:0"
    pn="Stdlib.PArith.BinPos.Pos."
    bn="Stdlib.NArith.BinNat.N."
    core="Corelib.Init."
    mc="mathcomp.boot.ssrnat."
    rb="Stdlib.Bool.Bool."
    booltype="i:Corelib.Init.Datatypes.bool:0"
    zn="Stdlib.ZArith.BinInt.Z."
    nn="Stdlib.Arith.PeanoNat.Nat."
    binary["c:" zn "compare"]=binary["c:" nn "compare"]="compare"
    binary["c:" pn "compare"]=binary["c:" bn "compare"]="compare"
    split("add sub mul max min le lt",both," ")
    for (i in both) {
        f=both[i]
        binary["c:" zn f]="Z." f
        if (f!="le" && f!="lt") binary["c:" nn f]="Nat." f
    }
    for (i in both) {
        f=both[i]
        binary["c:" bn f]="Nat." f
        binary["c:" pn f]=(f=="sub"?"psub":"Nat." f)
    }
    unary["c:" pn "pred"]="ppred"
    unary["c:" bn "pred"]="Nat.pred"
    unary["c:" pn "succ"]=unary["c:" bn "succ"]="S"
    unary["c:" bn "double"]="twice"
    unary["c:" pn "pred_double"]="predDouble"
    unary["c:" bn "div2"]="half"
    unary["c:" pn "div2"]="positiveHalf"
    unary["c:" pn "div2_up"]="ceilhalf"
    unary["c:" bn "even"]="even"
    unary["c:" bn "odd"]="odd"
    unary["c:" bn "of_nat"]="identity"
    unary["c:" bn "to_nat"]="identity"
    unary["c:" pn "to_nat"]="identity"
    binary["c:" bn "div"]="Nat.tdiv"
    binary["c:" bn "modulo"]="Nat.tmod"
    binary["c:" nn "div"]="Nat.div"
    binary["c:" nn "modulo"]="Nat.modulo"
    binary["c:" zn "quot"]="Z.quot"
    binary["c:" bn "divide"]=binary["c:" nn "divide"]=binary["c:" zn "divide"]="dvd"
    binary["c:" nn "pow"]=binary["c:" zn "pow"]="power"
    binary["c:" zn "rem"]="Z.rem"
    binary["c:Int.tdiv"]="Z.tdiv"
    binary["c:Int.fdiv"]="Z.fdiv"
    binary["c:Int.fmod"]="Z.fmod"
    binary["c:Int.bmod"]="Z.bmod"
    binary["c:Int.tmod"]="Z.tmod"
    for (i in both) if (both[i]!="le" && both[i]!="lt")
        binary["c:" core "Nat." both[i]]="Nat." both[i]
    binary["i:" core "Peano.le:0"]="le"
    binary["c:" core "Peano.lt"]="lt"
    binary["c:" core "Logic.iff"]="iff"
    binary["i:" core "Logic.and:0"]="and"
    binary["i:" core "Logic.or:0"]="or"
    unary["c:" core "Logic.not"]="not"
    unary["k:" core "Datatypes.nat:0:2"]="S"
    for (i in both) if (both[i]!="le" && both[i]!="lt")
        binary["c:" mc both[i] "n"]="Nat." both[i]
    binary["c:" mc "leq"]="le"
    split("opp pred succ abs",ops," ")
    for (i in ops) unary["c:" zn ops[i]]="Z." ops[i]
    binary["c:And"]="and"; binary["c:Or"]="or"; binary["c:Iff"]="iff"
    unary["c:Not"]="not"; unary["c:Nat.succ"]="S"
    unary["c:" core "Nat.pred"]=unary["c:" nn "pred"]="Nat.pred"
    unary["c:Nat.pred"]="Nat.pred"
    unary["c:" nn "div2"]="half"
    unary["c:" mc "half"]="half"
    unary["c:" mc "double"]="twice"
    unary["c:" mc "uphalf"]="ceilhalf"
    unary["c:" zn "sgn"]="sgn"
    unary["c:" zn "of_nat"]="toZ"
    unary["c:" zn "to_nat"]=unary["c:Int.toNat"]="toNat"
    unary["c:" zn "abs_nat"]=unary["c:Int.natAbs"]="natAbs"
    unary["c:Bool.not"]=unary["c:" core "Datatypes.negb"]="not"
    binary["c:Bool.and"]=binary["c:" core "Datatypes.andb"]="and"
    binary["c:Bool.or"]=binary["c:" core "Datatypes.orb"]="or"
    binary["c:Bool.xor"]=binary["c:" core "Datatypes.xorb"]="xor"
    binary["c:" core "Datatypes.implb"]="implies"
    binary["c:" rb "eqb"]="beq"
    unary["c:Int.sign"]="sgn"
    unary["c:Int.ofNat"]="toZ"
    binary["c:Nat.dist"]="distance"
    unary["c:" mc "odd"]="odd"
    binary["c:Corelib.ssr.ssrbool.addb"]="xor"
    for (i=1;i<=2;i++) {
        prefix="c:" (i==1?nn:zn)
        unary[prefix "even"]="even"
        unary[prefix "odd"]="odd"
        binary[prefix "eqb"]="beq"
        binary[prefix "leb"]="le"
        binary[prefix "ltb"]="lt"
    }
}
function reject(reason,expected) {
    if (!error) {
        error=reason
        if (trace!="") print id,reason,cursor-1,(cursor>1 && cursor<=total+1?tokens[cursor-1]:"-"),(expected!=""?expected:"-") > trace
    }
    return ""
}
function take(x) { if (tokens[cursor++]!=x) reject("instance",x) }
function leanOp(f,arity,    cls,domain,inst,z,boolean) {
    domain=tokens[cursor]
    z=domain=="c:Int"
    boolean=domain=="c:Bool"
    if(id~/^GenericBool[.]/ && boolean && arity==4 && f=="c:SDiff.sdiff@[0]"){
        take(domain);take("a:2");take("c:BooleanAlgebra.toSDiff@[0]")
        take(domain);take("c:Bool.instBooleanAlgebra")
        return "sdiff"
    }
    if(id~/^GenericBool[.]/ && boolean && arity==5 && (f=="c:bihimp@[0]" || f=="c:symmDiff@[0]")){
        cls=f=="c:bihimp@[0]"?"Min":"Max"
        take(domain);take("c:Bool.inst" cls);take("a:2")
        take("c:BooleanAlgebra.to" (cls=="Min"?"HImp":"SDiff") "@[0]")
        take(domain);take("c:Bool.instBooleanAlgebra")
        return cls=="Min"?"beq":"xor"
    }
    if(id~/^GenericBool[.]/ && boolean && arity==4 && (f=="c:Min.min@[0]" || f=="c:Max.max@[0]")){
        take(domain); take("c:Bool.inst" substr(f,3,3))
        return f=="c:Min.min@[0]"?"and":"or"
    }
    if(id~/^GenericBool[.]/ && boolean && arity==4 && f=="c:HImp.himp@[0]"){
        take(domain); take("a:2");take("c:BooleanAlgebra.toHImp@[0]"); take(domain);take("c:Bool.instBooleanAlgebra")
        return "implies"
    }
    if(id~/^GenericBool[.]/ && boolean && arity==6 && f~/^c:H(Add|Sub|Mul)\./){
        cls=substr(f,4,3)
        if(f!="c:H" cls ".h" cls "@[0%2C%200%2C%200]")return reject("operator")
        take(domain);take(domain);take(domain);take("a:2");take("c:instH" cls "@[0]");take(domain)
        take("c:inst" cls "Bool_mathlib")
        return cls=="Mul"?"and":"xor"
    }
    if (!z && !boolean && domain!="c:Nat") return reject("instance")
    if (!boolean && arity==4 && f=="c:Dvd.dvd@[0]") {
        take(domain); take(z?"c:Int.instDvd":"c:Nat.instDvd")
        return "dvd"
    }
    if (!boolean && arity==6 && f=="c:HPow.hPow@[0%2C%200%2C%200]") {
        take(domain); take("c:Nat"); take(domain)
        take("a:3"); take("c:instHPow@[0%2C%200]"); take(domain); take("c:Nat")
        take("a:2")
        if(tokens[cursor]=="c:instPowNat@[0]"){
            cursor++;take(domain)
            take(z?"c:Int.instNatPow":"c:instNatPowNat")
        }else{
            take("c:Monoid.toNatPow@[0]"); take(domain)
            take(z?"c:Int.instMonoid":"c:Nat.instMonoid")
        }
        return "power"
    }
    if (arity==4 && (f=="c:Min.min@[0]" || f=="c:Max.max@[0]")) {
        cls=substr(f,3,3)
        take(domain)
        take(z?"c:Int.inst" cls:(cls=="Min"?"c:instMinNat":"c:Nat.instMax"))
        return (z?"Z.":"Nat.") tolower(cls)
    }
    if (arity==4 && (f=="c:LE.le@[0]" || f=="c:LT.lt@[0]")) {
        cls=substr(f,3,2)
        take(domain); take(boolean?"c:Bool.inst" cls:(z?"c:Int.inst" cls "Int":"c:inst" cls "Nat"))
        return (z?"Z.":"") tolower(cls)
    }
    if (arity!=6) return reject("arity")
    cls=substr(f,4,3)
    if (f!="c:H" cls ".h" cls "@[0%2C%200%2C%200]" || cls !~ /^(Add|Sub|Mul|Div|Mod)$/)
        return reject("operation")
    take(domain); take(domain); take(domain); take("a:2"); take("c:instH" cls "@[0]"); take(domain)
    inst=(cls=="Div" || cls=="Mod") ? "c:Nat.inst" cls : "c:inst" cls "Nat"
    take(z?"c:Int.inst" cls:inst)
    if (cls=="Mod" || cls=="Div") return (z?"Z.e":"Nat.t") tolower(cls)
    return (z?"Z.":"Nat.") tolower(cls)
}
# These operands must be natural even when the enclosing theorem has mixed
# binders. Check the sort at each leaf and the concrete instance at each node.
function natural(depth,    token,idx,f,op,l,r) {
    if (error || depth>32 || cursor>total) return reject("depth")
    token=tokens[cursor++]
    if (token~/^v:(0|[1-9][0-9]*)$/) {
        idx=bound-substr(token,3)
        if (idx<1 || idx>bound || !symbol[idx] || binderType[idx]!="c:Nat") return reject("natural-operand")
        return symbol[idx]
    }
    f=tokens[cursor++]
    if (token=="a:1" && (f=="c:Nat.succ" || f=="c:Nat.pred"))
        return "(" unary[f] " " natural(depth+1) ")"
    if (tokens[cursor]!="c:Nat") return reject("natural-operand")
    if (token=="a:3" && f=="c:OfNat.ofNat@[0]") {
        cursor-=2
        return expr(depth)
    }
    if (token!="a:4" && token!="a:6") return reject("natural-operand")
    op=leanOp(f,substr(token,3)+0)
    if (op!~/^(Nat\.(add|sub|mul|tdiv|tmod|min|max)|power)$/) return reject("natural-operand")
    l=natural(depth+1); r=natural(depth+1)
    return "(" op " " l " " r ")"
}
# Nested binders keep their original scope, including proof slots.
# Restrict the witness to a full mathematical carrier. Positive and
# bounded subtypes would need explicit range predicates.
function scalarSort(tok) {
    if(tok==(lean?"c:Nat":nat))return "N"
    if(tok==(lean?"c:Int":ztype))return "Z"
    return ""
}
function positiveConstant(depth,    token,bit,value){
    if(depth>19 || cursor>total)return reject("positive-literal")
    token=tokens[cursor++]
    if(token=="k:" numbers "positive:0:3")return 1
    if(token!="a:1")return reject("positive-literal")
    bit=tokens[cursor++]
    if(bit!="k:" numbers "positive:0:1" && bit!="k:" numbers "positive:0:2")
        return reject("positive-literal")
    value=positiveConstant(depth+1)
    return 2*value+(bit=="k:" numbers "positive:0:1")
}
function quantifiedSort(tok){
    if(boolean)return tok==(lean?"c:Bool":booltype)?"B":""
    return scalarSort(tok)
}
function quantifiedScalar(depth,kind,    sort,var,body) {
    sort=quantifiedSort(tokens[cursor])
    if(!sort || id~/^(BN|Pos)\./)return reject("quantifier-domain")
    if(++witnesses>12)return reject("quantifier-count")
    var="witness" witnesses
    symbol[++bound]=var
    binderType[bound]=tokens[cursor++]
    body=expr(depth+1)
    bound--
    return "(" kind sort " " var " " body ")"
}
# Only the exact concrete structures in ScalarBridges.lean are supported.
function scalarPredicate(f,arity,depth,    ty,x,y,isNat,rel,eq,mul) {
    predicateView=1
    ty=tokens[cursor++];isNat=ty=="c:Nat"
    if(!isNat && ty!="c:Int")return reject("predicate-carrier")
    if(arity==3 && f~/^c:(IsSquare|IsIdempotentElem|Is(Left|Right)?Regular)@\[0\]$/){
        take(isNat?"c:instMulNat":"c:Int.instMul")
        x=expr(depth+1)
        if(length(x)>650)return reject("predicate-size")
        eq=isNat?"(@eq nat ":"(@eq Z "
        mul=isNat?"(Nat.mul ":"(Z.mul "
        if(f=="c:IsSquare@[0]"){
            if(++witnesses>12)return reject("quantifier-count")
            y="witness" witnesses
            return "(some" (isNat?"N":"Z") " " y " " eq x " " mul y " " y ")))"
        }
        if(f=="c:IsIdempotentElem@[0]")return eq mul x " " x ") " x ")"
        # ScalarBridges checks both cancellation directions on both carriers.
        return "(not " eq x (isNat?" O))":" Z0))")
    }
    if(arity==3 && f=="c:IsAddUnit@[0]" && isNat){
        take("c:Nat.instAddMonoid")
        return "(@eq nat " expr(depth+1) " O)"
    }
    if(arity==3 && (f=="c:Irreducible@[0]" || f=="c:Prime@[0]")){
        if(f=="c:Irreducible@[0]")take(ty ".instMonoid")
        else if(isNat)take("c:Nat.instCommMonoidWithZero")
        else{
            take("a:2");take("c:CommSemiring.toCommMonoidWithZero@[0]")
            take(ty);take("c:Int.instCommSemiring")
        }
        x=expr(depth+1)
        if(!isNat)x="(natAbs " x ")"
        return "(prime " x ")"
    }
    if(arity!=4 || f!~/^c:(IsCoprime|IsRelPrime|Associated)@\[0\]$/)
        return reject("predicate-arity")
    take(ty (f=="c:IsCoprime@[0]"?".instCommSemiring":".instMonoid"))
    x=expr(depth+1);y=expr(depth+1)
    if(isNat && f=="c:IsCoprime@[0]")return "(or (Nat.unit " x ") (Nat.unit " y "))"
    if(!isNat){x="(natAbs " x ")";y="(natAbs " y ")"}
    rel=f=="c:Associated@[0]"?"@eq nat":"coprime"
    return "(" rel " " x " " y ")"
}
function intAddGroup(){
    take("a:2");take("c:AddGroup.toSubNegMonoid@[0]");take("c:Int")
    if(tokens[cursor]=="c:Int.instAddGroup"){cursor++;return}
    take("a:2");take("c:AddCommGroup.toAddGroup@[0]");take("c:Int");take("c:Int.instAddCommGroup")
}
function scalarMultiple(depth,   scalar,ty,x,y){
    predicateView=1
    scalar=tokens[cursor++];ty=tokens[cursor++]
    if(ty!~/^c:(Nat|Int)$/ || (scalar!="c:Nat" && !(scalar==ty && ty=="c:Int")))
        return reject("smul-domain")
    take(ty);take("a:3");take("c:instHSMul@[0%2C%200]");take(scalar);take(ty)
    if(scalar=="c:Int"){
        take("a:2");take("c:SubNegMonoid.toZSMul@[0]");take(ty);intAddGroup()
        x=expr(depth+1)
    }else{
        take("a:2");take("c:AddMonoid.toNatSMul@[0]");take(ty)
        if(ty=="c:Int" && tokens[cursor]=="a:2"){
            take("a:2");take("c:SubNegMonoid.toAddMonoid@[0]");take(ty);intAddGroup()
        }else take(ty ".instAddMonoid")
        x=natural(depth+1)
        if(ty=="c:Int")x="(toZ " x ")"
    }
    y=expr(depth+1)
    return "(" (ty=="c:Int"?"Z":"Nat") ".mul " x " " y ")"
}
function divisorOp(ty,token,f,    prefix){
    if(token!="a:2")return ""
    if(lean){
        if(ty!="c:Nat" || f!~/^c:(Nat|Int)\.(gcd|lcm)$/)return ""
        return substr(f,7)
    }
    if(ty!=nat && ty!=ztype)return ""
    prefix="c:" (ty==nat?nn:zn)
    if(f==prefix "gcd")return "gcd"
    if(f==prefix "lcm")return "lcm"
    return ""
}
function divisorArgs(depth,    f,l,r){
    f=tokens[cursor+1];cursor+=2
    if(f~/^c:Nat\./){
        l=natural(depth+1);r=natural(depth+1)
    }else{
        l=expr(depth+1);r=expr(depth+1)
        if(f~/^c:Int\./){l="(natAbs " l ")";r="(natAbs " r ")"}
    }
    return l " " r
}
function expr(depth,    token,idx,f,arity,op,l,r,n,b,ty) {
    if (error || depth>32 || cursor>total) return reject("depth")
    token=tokens[cursor++]
    if(token in ordering)return ordering[token]
    if (token~/^p:/ || (lean && token~/^[hs]:/)) {
        if(token~/^s:/)predicateView=1
        if(quantifiedSort(tokens[cursor]))return quantifiedScalar(depth,"all")
        # A nondependent nested implication. An actual use of the bound
        # proof is rejected by the variable case below.
        l=expr(depth+1)
        symbol[++bound]=""
        r=expr(depth+1)
        bound--
        return "(imp " l " " r ")"
    }
    if (token~/^v:[0-9]+$/) {
        idx=bound-substr(token,3)
        if (idx<1 || !symbol[idx]) return reject("dependent-proof")
        return symbol[idx]
    }
    if (id~/^(BN|Pos)\./) {
        if(token=="k:" numbers "N:0:1")return "O"
        if(token=="k:" numbers "positive:0:3")return "(S O)"
        if(token=="a:1" && tokens[cursor]=="k:" numbers "N:0:2"){
            cursor++;return expr(depth+1)
        }
        if(token=="a:1" && (tokens[cursor]=="k:" numbers "positive:0:1" || tokens[cursor]=="k:" numbers "positive:0:2")){
            f=tokens[cursor++]; l=expr(depth+1)
            return f=="k:" numbers "positive:0:1"?"(S (twice " l "))":"(twice " l ")"
        }
    }
    if (token=="k:Corelib.Init.Datatypes.nat:0:1") return "O"
    if (token=="k:Corelib.Numbers.BinNums.Z:0:1") return "Z0"
    if (token=="c:Bool.true" || token=="k:Corelib.Init.Datatypes.bool:0:1") return "true"
    if (token=="c:Bool.false" || token=="k:Corelib.Init.Datatypes.bool:0:2") return "false"
    if (token!~/^a:[1-6]$/) return reject("term")
    arity=substr(token,3)+0
    f=tokens[cursor++]
    if(lean && arity==6 && f=="c:HSMul.hSMul@[0%2C%200%2C%200]")
        return scalarMultiple(depth)
    if(lean && arity==3 && f=="c:Int.ModEq"){
        predicateView=1
        n=expr(depth+1);l=expr(depth+1);r=expr(depth+1)
        return "(dvd " n " (Z.sub " r " " l "))"
    }
    if(lean && f~/^c:(IsSquare|IsIdempotentElem|Is(Left|Right)?Regular|IsAddUnit|Irreducible|Prime|IsCoprime|IsRelPrime|Associated)@\[0\]$/)
        return scalarPredicate(f,arity,depth)
    if(lean && arity==4 && (f=="c:CovBy@[0]" || f=="c:WCovBy@[0]")){
        predicateView=1
        take(domain)
        if(f=="c:CovBy@[0]")take(boolean?"c:Bool.instLT":(z?"c:Int.instLTInt":"c:instLTNat"))
        else if(!boolean && !z)take("c:Nat.instPreorder")
        else{
            take("a:2");take("c:PartialOrder.toPreorder@[0]");take(domain)
            if(boolean)take("c:Bool.instPartialOrder")
            else{
                take("a:2");take("c:SemilatticeInf.toPartialOrder@[0]");take(domain)
                take("a:2");take("c:Lattice.toSemilatticeInf@[0]");take(domain);take("c:instLatticeInt")
            }
        }
        l=expr(depth+1);r=expr(depth+1)
        if(boolean)return "(" (f=="c:CovBy@[0]"?"lt":"le") " " l " " r ")"
        op="(@eq " type " (" (z?"Z.succ":"S") " " l ") " r ")"
        if(f=="c:CovBy@[0]")return op
        return "(or (@eq " type " " l " " r ") " op ")"
    }
    # Eliminate at equality, using the defining divisibility properties.
    # Lean Int returns a natural. Rocq Z returns a nonnegative integer.
    if(arity==3 && f==(lean?"c:Eq@[1]":"i:Corelib.Init.Logic.eq:0") &&
       (op=divisorOp(tokens[cursor],tokens[cursor+1],tokens[cursor+2]))!=""){
        predicateView=1
        ty=tokens[cursor++]
        l=divisorArgs(depth)
        if(divisorOp(ty,tokens[cursor],tokens[cursor+1])==op){
            r=divisorArgs(depth)
            return "(" op "Pair" (ty==ztype?"Z":"") " " l " " r ")"
        }
        if(lean && tokens[cursor]=="a:1" && tokens[cursor+1]=="c:Int.natAbs"){
            cursor+=2;n="(natAbs " expr(depth+2) ")"
        }else n=lean?natural(depth+1):expr(depth+1)
        if(op=="gcd" && n=="(S O)")return "(coprime " l ")"
        return "(" op "Eq" (ty==ztype?"Z":"") " " l " " n ")"
    }
    if(arity==2 && f==(lean?"c:Exists@[1]":"i:Corelib.Init.Logic.ex:0")){
        ty=tokens[cursor++]
        if(!quantifiedSort(ty) || tokens[cursor++]!~/^l:/ || tokens[cursor]!=ty)
            return reject("existential-predicate")
        return quantifiedScalar(depth,"some")
    }
    if(!lean && arity==2 && (f=="c:" zn "gt" || f=="c:" zn "ge" ||
            f=="c:" core "Peano.gt" || f=="c:" core "Peano.ge")){
        reversedOrder=1
        l=expr(depth+1); r=expr(depth+1)
        return "(" (f~/\.gt$/?"lt":"le") " " r " " l ")"
    }
    if (lean && arity==1 && (f=="c:Nat.Prime" || f=="c:Int.negSucc"))
        return "(" (f=="c:Nat.Prime"?"prime":"negSucc") " " natural(depth+1) ")"
    if (lean && arity==2 && f=="c:Nat.Coprime") {
        l=natural(depth+1); r=natural(depth+1)
        return "(coprime " l " " r ")"
    }
    if (lean && arity==3 && f=="c:Nat.ModEq") {
        n=natural(depth+1); l=natural(depth+1); r=natural(depth+1)
        return "(modEq " n " " l " " r ")"
    }
    if(id~/^GenericBool[.]/ && boolean && arity==2 && (f=="c:Top.top@[0]" || f=="c:Bot.bot@[0]")){
        take(domain);take("a:2");take("c:BooleanAlgebra.to" substr(f,3,3) "@[0]");take(domain);take("c:Bool.instBooleanAlgebra")
        return f=="c:Top.top@[0]"?"true":"false"
    }
    if(id~/^GenericBool[.]/ && boolean && arity==3 && f=="c:HasCompl.compl@[0]"){
        take(domain);take("a:2");take("c:BooleanAlgebra.toHasCompl@[0]");take(domain);take("c:Bool.instBooleanAlgebra")
        return "(not " expr(depth+1) ")"
    }
    if(id~/^GenericBool[.]/ && boolean && arity==3 && f=="c:Neg.neg@[0]"){
        take(domain);take("c:instNegBool_mathlib")
        return expr(depth+1)
    }
    if(id~/^GenericBool[.]/ && boolean && arity==3 && f=="c:OfNat.ofNat@[0]" && tokens[cursor]=="c:Bool"){
        take(domain); n=tokens[cursor++]
        if(n!="n:0" && n!="n:1")return reject("literal")
        take("a:2");take(n=="n:0"?"c:Zero.toOfNat0@[0]":"c:One.toOfNat1@[0]");take(domain)
        take(n=="n:0"?"c:instZeroBool_mathlib":"c:instOneBool_mathlib")
        return n=="n:0"?"false":"true"
    }
    if (arity==4 && f=="c:abs@[0]") {
        take("c:Int"); take("c:instLatticeInt"); take("c:Int.instAddGroup")
        return "(Z.abs " expr(depth+1) ")"
    }
    if (arity==3 && (f=="c:Even@[0]" || f=="c:Odd@[0]")) {
        ty=tokens[cursor++]
        if(f=="c:Odd@[0]" && ty=="c:Nat")predicateView=1
        if (ty!="c:Nat" && ty!="c:Int") return reject("parity-domain")
        if (f=="c:Even@[0]") take(ty=="c:Nat"?"c:instAddNat":"c:Int.instAdd")
        else take(ty ".instSemiring")
        return (f=="c:Even@[0]"?"(even ":"(odd ") expr(depth+1) ")"
    }
    if (boolean && arity==4 && f=="c:cond@[1]") {
        take(domain)
        b=expr(depth+1); l=expr(depth+1); r=expr(depth+1)
        return "(cond " b " " l " " r ")"
    }
    if (boolean && arity==4 && (f=="c:BEq.beq@[0]" || f=="c:bne@[0]")) {
        take(domain); take("a:2"); take("c:instBEqOfDecidableEq@[0]")
        take(domain); take("c:instDecidableEqBool")
        l=expr(depth+1); r=expr(depth+1)
        return "(" (f=="c:bne@[0]"?"xor":"beq") " " l " " r ")"
    }
    if(arity==3 && f=="c:IsUnit@[0]" && tokens[cursor]~/^c:(Nat|Int)$/){
        ty=tokens[cursor++];take(ty ".instMonoid")
        return "(" (ty=="c:Nat"?"Nat":"Z") ".unit " expr(depth+1) ")"
    }
    if(lean && arity==3 && ((f=="c:Nat.cast@[0]" && tokens[cursor]=="c:Nat") ||
       (f=="c:Int.cast@[0]" && tokens[cursor]=="c:Int"))){
        predicateView=1
        ty=tokens[cursor++]
        take(ty=="c:Nat"?"c:instNatCastNat":"c:instIntCastInt")
        return expr(depth+1)
    }
    if (arity==3 && f=="c:Nat.cast@[0]") {
        take("c:Int"); take("c:instNatCastInt")
        return "(toZ " expr(depth+1) ")"
    }
    if (arity==3 && f=="c:Neg.neg@[0]") {
        take("c:Int"); take("c:Int.instNegInt")
        return "(Z.opp " expr(depth+1) ")"
    }
    if (!lean && arity==1 && (f=="k:" numbers "Z:0:2" || f=="k:" numbers "Z:0:3")) {
        n=positiveConstant(0)
        if(error || n>999999)return reject("positive-literal")
        l=n==1?"(Zpos xH)":("litZ" n)
        return f=="k:" numbers "Z:0:3"?"(Z.opp " l ")":l
    }
    if (f=="c:OfNat.ofNat@[0]" && arity==3) {
        ty=tokens[cursor++]; n=tokens[cursor++]
        if (ty!="c:Nat" && ty!="c:Int") return reject("literal-type")
        take("a:1"); take(ty=="c:Int"?"c:instOfNat":"c:instOfNatNat"); take(n)
        if (n=="n:0") return ty=="c:Int"?"Z0":"O"
        if (n=="n:1") return ty=="c:Int"?"(Zpos xH)":"(S O)"
        if (n=="n:2") return ty=="c:Int"?"(Z.succ (Zpos xH))":"(S (S O))"
        if(n~/^n:[1-9][0-9]{0,5}$/)return (ty=="c:Int"?"litZ":"litN") substr(n,3)
        return reject("literal")
    }
    if (f=="c:Corelib.Init.Datatypes.is_true" && arity==1) {
        if (tokens[cursor]!="a:2" || tokens[cursor+1]!="c:" mc "leq") return reject("boolean")
        return expr(depth+1)
    }
    if (arity==1 && f in unary) {
        if(f=="c:" core "Nat.pred")predicateView=1
        return "(" unary[f] " " expr(depth+1) ")"
    }
    if (lean && arity==4 && f=="c:Ord.compare@[0]"){
        ty=tokens[cursor++]
        if(ty!="c:Int" && ty!="c:Nat")return reject("comparison-domain")
        take(ty=="c:Int"?"c:instOrdInt":"c:instOrdNat")
        l=expr(depth+1);r=expr(depth+1)
        return "(compare " l " " r ")"
    }
    if (arity==3 && (f=="i:Corelib.Init.Logic.eq:0" || f=="c:Eq@[1]" || f=="c:Ne@[1]")) {
        ty=tokens[cursor++]
        # Lean Prop has proof irrelevance and propositional extensionality.
        # Equality here is logical equivalence, never equality of proof terms.
        if (lean && ty=="u:0") op="iff"
        else if (ty==(lean?"c:Ordering":comparison)) op="@eq Z"
        else if (ty==nat || ty=="c:Nat" || ty==posType || ty==binType) op="@eq nat"
        else if (ty==ztype || ty=="c:Int") op="@eq Z"
        else if (ty==booltype || ty=="c:Bool") op="@eq bool"
        else return reject("equality-type")
    } else if (arity==2 && f in binary) op=binary[f]
    else if (lean) op=leanOp(f,arity)
    else if (arity==2 && (f=="c:" zn "div" || f=="c:" zn "modulo"))
        op=f=="c:" zn "div"?"Z.fdiv":"Z.fmod"
    else return reject("operation")
    l=expr(depth+1); r=expr(depth+1)
    l="(" op " " l " " r ")"
    return f=="c:Ne@[1]"?"(not " l ")":l
}
# These closed MathComp theorems use ssrfun definitions as their
# entire type. Expand only concrete homogeneous nat instances.
function mcOp(x){
    if(index(x,"c:" mc)!=1 || binary[x]!~/^Nat\.(add|sub|mul|max|min)$/)
        return reject("ssrfun-operation")
    return "(" binary[x] " "
}
function ssrLaw(    law,f,g,left,right,vars){
    law=tokens[2];sub(/^c:Corelib\.ssr\.ssrfun\./,"",law)
    if(tokens[3]!=nat)return reject("ssrfun-domain")
    predicateView=1
    vars="x y z"
    if(law=="associative" && tokens[1]=="a:2" && total==4){
        f=mcOp(tokens[4])
        left=f "x " f "y z))"; right=f f "x y) z)"
    }else if(law=="interchange" && tokens[1]=="a:3" && total==5){
        f=mcOp(tokens[4]);g=mcOp(tokens[5]);vars=vars " t"
        left=f g "x y) " g "z t))"; right=g f "x z) " f "y t))"
    }else if(tokens[4]!=nat)return reject("ssrfun-domain")
    else if(law~/^(left_|right_)?commutative$/ && tokens[1]=="a:3" && total==5){
        f=mcOp(tokens[5])
        if(law=="commutative"){
            vars="x y";left=f "x y)";right=f "y x)"
        }else if(law=="left_commutative"){
            left=f "x " f "y z))"; right=f "y " f "x z))"
        }else{
            left=f f "x y) z)"; right=f f "x z) y)"
        }
    }else if(law~/^(left|right)_distributive$/ && tokens[1]=="a:4" && total==6){
        f=mcOp(tokens[5]);g=mcOp(tokens[6])
        if(law=="left_distributive"){
            left=f g "x y) z)"; right=g f "x z) " f "y z))"
        }else{
            left=f "x " g "y z))"; right=g f "x y) " f "x z))"
        }
    }else return reject("ssrfun-signature")
    return id ": forall " vars " : nat, (@eq nat " left " " right ")"
}
function decode(    args,hyp,v,a,b,goal,ty) {
    cursor=1; bound=0; witnesses=0; reversedOrder=predicateView=0
    if(!lean && id~/^MC\./ && tokens[2]~/^c:Corelib\.ssr\.ssrfun\./)return ssrLaw()
    domain=tokens[2]
    boolean=domain==(lean?"c:Bool":booltype)
    z=domain==ztype || domain=="c:Int"
    if (boolean!=(id~/^(GenericBool|Bool)\./)) return reject("domain")
    if (id~/^BN\./ && domain!=binType) return reject("domain")
    if (id~/^Pos\./ && domain!=posType) return reject("domain")
    if (id!~/^(BN|Pos)\./ && !boolean && domain!=(lean?(z?"c:Int":"c:Nat"):(z?ztype:nat))) return reject("domain")
    type=boolean?"bool":(z?"Z":"nat")
    for (v in used) delete used[v]
    while (!error && tokens[cursor]~/^[phs]:/) {
        v=substr(tokens[cursor++],3)
        binderType[bound+1]=tokens[cursor]
        # Move only closed scalar binders past premises. De Bruijn indices
        # still count every original binder, including proofs.
        if (tokens[cursor]==domain || (!boolean && scalarSort(tokens[cursor]))) {
            if(id~/^(BN|Pos)\./ && tokens[cursor]!=domain) return reject("mixed-domain")
            ty=(tokens[cursor]==ztype || tokens[cursor]=="c:Int")?"Z":"nat"
            cursor++
            if (v!~/^[a-z][0-9]?$/ || used[v]++) {
                v="x" bound
                if (bound>9 || used[v]++) return reject("binder")
            }
            args=args (args?" ":"") v (ty!=type && !boolean?"@" ty:"")
        } else {
            a=expr(0)
            hyp=hyp " (_ : " a ")"
            v=""
        }
        symbol[++bound]=v
    }
    goal=expr(0)
    if (cursor!=total+1) reject("trailing")
    ty=args " : " type
    return id ": forall " (hyp?"(" ty ")" hyp:ty) ", " goal
}
{
    if ($1!="D1" || NF!=7 || ($2!="lean" && $2!="rocq")) exit 2
    lean=$2=="lean"
    id=$3
    if (!lean && index(id,bn)==1) id="BN." substr(id,length(bn)+1)
    else if (!lean && sub(/^Stdlib\.omega\.OmegaLemmas\./,"Omega.",id)) {}
    else if (!lean && index(id,pn)==1) id="Pos." substr(id,length(pn)+1)
    else if (!lean && index(id,nn)==1) id="Nat." substr(id,length(nn)+1)
    else if (!lean && index(id,zn)==1) id="Z." substr(id,length(zn)+1)
    else if (!lean && index(id,mc)==1) id="MC." substr(id,length(mc)+1)
    else if (!lean && index(id,rb)==1) id="Bool." substr(id,length(rb)+1)
    else if (!lean && sub(/^Stdlib\.ZArith\.Znat\./,"",id)) {
        if (id!~/^(Nat2Z|Z2Nat|Zabs2Nat)\./) {print $2,$3,"namespace" > rejected; next}
    }
    else if (lean && id~/^GenericBool\./) {
        if (substr(id,13)!=$7 || $5!~/^[phs]:[^ ]+ c:Bool /) {
            print $2,$3,"specialization" > rejected
            next
        }
    }
    else if (lean && id~/^Generic(Int|Nat)\./) {
        origin=id
        sub(/^[^.]+\./,"",origin)
        if ($7!=origin || $5!~ /^[phs]:[^ ]+ c:(Nat|Int) / ||
            (id~/^GenericNat\./)!=($5~/^[phs]:[^ ]+ c:Nat /)) {
            print $2,$3,"specialization" > rejected
            next
        }
    }
    else if (lean && directID!="") id=directID
    else if (lean && id~/^(Nat|Int|Bool)\./) sub(/^Int\./,"Z.",id)
    else { print $2,$3,"namespace" > rejected; next }
    error=""
    if (length($5)>8192 || id!~/^(Omega|BN|Pos|GenericBool|GenericNat|GenericInt|Nat|Z|MC|Bool|Nat2Z|Z2Nat|Zabs2Nat)\.[a-zA-Z0-9_]+$/ || $4=="external")
        error="signature"
    if (!error) {
        total=split($5,tokens," ")
        row=decode()
    }
    if (error) print $2,$3,error > rejected
    else {
        if((reversedOrder || predicateView) && postpone!="")print id > postpone
        print row
    }
}
