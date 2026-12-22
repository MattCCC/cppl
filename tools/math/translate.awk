# Internal prefix trees produced by decode.awk from formal environment records.
# Consume a closed, first-order fragment. Reject the entire row on mismatch.
BEGIN {
    if (exact!="") {
        while ((getline key < exact)>0) guarded[key]=1
        if (close(exact)!=0) exit 2
    }
    op["add"]="+"; op["sub"]="-"; op["mul"]="*"
    op["lt"]="<"; op["le"]="<="; op["gt"]=">"; op["ge"]=">="
    op["and"]="&&"; op["or"]="||"; op["@eq"]="=="
    op["beq"]="=="; op["xor"]="!="
}
function fail(s) { if (!bad) bad=s; return "" }
function need(s) { if (t[pos++]!=s) fail("syntax") }
# A literal arm of ?: needs the same type as its mathematical counterpart.
# A closed arithmetic subterm also needs a typed operand before evaluation.
function numeral(x,signedDomain) {
    return x~/^[012]$/ ? (signedDomain?"@Z(":"@N(") x ")" : x
}
function balanced(l,r,    m,t,e,h) {
    if(length(l)+length(r)>120 || r=="0")return fail("balanced-size")
    l=numeral(l,1)
    m="@Z(" r ")"
    t="(" l " % " m ")"
    e="((" t " < 0) ? (" t " + " m ") : " t ")"
    h="((" m " + 1) / 2)"
    return "((" m " == 0) ? " l " : ((" e " < " h ") ? " e " : (" e " - " m ")))"
}
function signedDivision(f,l,r,    q,m,test,adjust,base) {
    if (length(l)+length(r)>180 || r=="0") return fail("total-division")
    if (substr(f,2)=="mod") l=numeral(l,1)
    q="(" l " / " r ")"; m="(" l " % " r ")"
    # Lean requires a nonnegative remainder. Rocq rounds towards minus
    # infinity, so a nonzero remainder has the sign of the divisor.
    if (substr(f,1,1)=="e") {
        test="(" m " < 0)"
        adjust=f=="ediv"?"((" r " < 0) ? (" q " + 1) : (" q " - 1))": \
            "((" r " < 0) ? (" m " - " r ") : (" m " + " r "))"
    } else {
        test="((" m " != 0) && ((" m " < 0) != (" r " < 0)))"
        adjust=f=="fdiv"?"(" q " - 1)":"(" m " + " r ")"
    }
    base=substr(f,2)=="div"?q:m
    return "((" r " == 0) ? " (base==q?"@Z(0)":l) " : (" test " ? " adjust " : " base "))"
}
function divides(x,y) {
    if(x=="0" || x=="@N(0)" || x=="@Z(0)")return "(" y " == 0)"
    return "((" x " == 0) ? (" y " == 0) : ((" y " % " x ") == 0))"
}
function boundDivisor(f,x,y) {
    return f~/^gcd/?divides(x,y):divides(y,x)
}
function term(depth,    f,l,r,a,z,first,second,optimal) {
    if (bad || depth>32 || pos>count) return fail("syntax")
    f=t[pos++]
    if (f=="(") {
        l=term(depth+1)
        need(")")
        return l
    }
    if (f in vars) return f
    if(f~/^lit[NZ][1-9][0-9]{0,5}$/)return "@" substr(f,4,1) "(" substr(f,5) ")"
    if (f~/^(all|some)[NZB]$/) {
        a=t[pos++]
        if(a!~/^witness([1-9]|1[012])$/ || a in vars)return fail("quantifier-binder")
        vars[a]=1
        l=term(depth+1)
        delete vars[a]
        if(length(l)>980)return fail("size")
        return "(" (f~/^all/?"forall":"exists") " (" (f~/B$/?"bool":"@" substr(f,length(f))) " " a ") { " l " })"
    }
    if (f=="true" || f=="false") return f
    if (f=="cmpEq")return "@Z(0)"
    if (f=="cmpLt")return "(0 - @Z(1))"
    if (f=="cmpGt")return "@Z(1)"
    if (f=="swapCmp")return "(0 - " term(depth+1) ")"
    if (f=="compare"){
        l=term(depth+1);r=term(depth+1)
        if(length(l)+length(r)>300 || l==r)return fail("comparison")
        return "((" l " < " r ") ? (0 - @Z(1)) : ((" r " < " l ") ? @Z(1) : @Z(0)))"
    }
    if (f=="even" || f=="odd")
        return "((" term(depth+1) " % 2) " (f=="even"?"==":"!=") " 0)"
    if (f=="negSucc") return "(0 - (@Z(" term(depth+1) ") + 1))"
    # Nat.prime_def_lt' and Nat.coprime_iff_isRelPrime. Every possible
    # nontrivial positive divisor is factor+2. This also excludes (0,0),
    # whose two entries are divisible by 2. Source binders have one letter
    # and at most one digit, so the local quantifier cannot capture one.
    if (f=="prime" || f=="coprime") {
        l=numeral(term(depth+1),0)
        if (f=="coprime") r=numeral(term(depth+1),0)
        if (length(l)+length(r)>480) return fail("size")
        a="((" l " % (factor + 2)) != 0)"
        if (f=="prime")
            return "((2 <= " l ") && (forall (@N factor) { ((" l " <= (factor + 2)) || " a ") }))"
        return "(forall (@N factor) { (" a " || ((" r " % (factor + 2)) != 0)) })"
    }
    # Nat.ModEq n a b is a % n = b % n. Lean's a % 0 is a.
    if (f=="modEq") {
        a=term(depth+1); l=numeral(term(depth+1),0); r=numeral(term(depth+1),0)
        if (length(a)+length(l)+length(r)>480) return fail("size")
        if (a=="0") return "(" l " == " r ")"
        return "((" a " == 0) ? (" l " == " r ") : ((" l " % " a ") == (" r " % " a ")))"
    }
    if (f=="distance") {
        l=term(depth+1); r=term(depth+1)
        if (length(l)+length(r)>256) return fail("size")
        return "((" l " < " r ") ? (" r " - " l ") : (" l " - " r "))"
    }
    if(f~/^(gcd|lcm)(Eq|Pair)Z?$/){
        z=f~/Z$/
        l=numeral(term(depth+1),z);r=numeral(term(depth+1),z);a=numeral(term(depth+1),z)
        if(length(l)+length(r)+length(a)>160)return fail("size")
        if(f~/Pair/){
            first="(" boundDivisor(f,"divisor",l) " && " boundDivisor(f,"divisor",r) ")"
            second="(" boundDivisor(f,"divisor",a) " && " boundDivisor(f,"divisor",numeral(term(depth+1),z)) ")"
            if(first==second || length(first)+length(second)>740)return fail("divisor-pair")
            return "(forall (@" (z?"Z":"N") " divisor) { ((" first " ==> " second ") && (" second " ==> " first ")) })"
        }
        first=boundDivisor(f,a,l)
        second=boundDivisor(f,a,r)
        optimal="((" boundDivisor(f,"divisor",l) " && " boundDivisor(f,"divisor",r) ") ==> " boundDivisor(f,"divisor",a) ")"
        return "((" (z?"(" a " >= 0) && ":"") first " && " second ") && (forall (@" (z?"Z":"N") " divisor) { " optimal " }))"
    }
    if (f=="dvd") {
        l=term(depth+1); r=term(depth+1)
        if (length(l)+length(r)>360) return fail("divisor")
        return divides(l,r)
    }
    if (f=="power") {
        l=term(depth+1); r=term(depth+1)
        if (r!="2" || length(l)>360) return fail("exponent")
        return "(" l " * " l ")"
    }
    if (boolean && f=="cond") {
        a=term(depth+1); l=term(depth+1); r=term(depth+1)
        return "(" a " ? " l " : " r ")"
    }
    if (f=="Z0" || f=="O") return "0"
    if (f=="Zpos") { need("xH"); return "1" }
    if (f=="@eq" && t[pos++]!~/^(Z|bool|nat)$/) return fail("type")
    z=sub(/^Z\./,"",f)
    if (!z) sub(/^Nat\./,"",f)
    if (f=="unit") {
        l=term(depth+1)
        if(length(l)>240)return fail("size")
        return z?"((" l " == 1) || (" l " == (0 - @Z(1))))":"(" l " == 1)"
    }
    if (boolean && f=="sdiff") {
        l=term(depth+1);r=term(depth+1)
        return "(" l " && (!" r "))"
    }
    if (f=="toZ") return "@Z(" term(depth+1) ")"
    if (f=="toNat" || f=="natAbs") {
        l=term(depth+1)
        if (length(l)>256) return fail("size")
        r=f=="toNat"?"@Z(0)":"(0 - " l ")"
        return "@N((" l " < 0) ? " r " : " l ")"
    }
    if (f=="not") return "(!" term(depth+1) ")"
    if (f=="imp" || (boolean && f=="implies")) {
        l=term(depth+1); r=term(depth+1)
        return "((!" l ") || " r ")"
    }
    if (f=="sgn") {
        l=term(depth+1)
        if (length(l)>256) return fail("size")
        return "((" l " < 0) ? (0 - @Z(1)) : ((" l " == 0) ? @Z(0) : @Z(1)))"
    }
    if (f=="identity")return term(depth+1)
    if (f=="psub" || f=="ppred" || f=="positiveHalf" || f=="predDouble"){
        l=term(depth+1)
        if(length(l)>240)return fail("size")
        if(f=="predDouble")return "((2 * " l ") - 1)"
        if(f=="positiveHalf")return "((" l " == 1) ? @N(1) : (" l " / 2))"
        r=f=="psub"?term(depth+1):"1"
        return "((" l " <= " r ") ? @N(1) : (" l " - " r "))"
    }
    if (f=="half") return "(" term(depth+1) " / 2)"
    if (f=="ceilhalf") return "((" term(depth+1) " + 1) / 2)"
    if (f=="twice") return "(2 * " numeral(term(depth+1),0) ")"
    if (!z && f=="pred") {
        l=term(depth+1)
        if (length(l)>256) return fail("size")
        return "((" l " == 0) ? @N(0) : (" l " - 1))"
    }
    if (z && f=="abs") {
        l=term(depth+1)
        if (length(l)>256) return fail("size")
        return "((" l " < 0) ? (0 - " l ") : " l ")"
    }
    if (f=="max" || f=="min") {
        l=term(depth+1)
        r=term(depth+1)
        if (l ~ /^[01]$/ || r ~ /^[01]$/) {
            # Use the operator's domain even in a mixed Nat/Int theorem.
            l=numeral(l,z); r=numeral(r,z)
        }
        if (length(l)+length(r)>384) return fail("size")
        return "((" l (f=="max"?" >= ":" <= ") r ") ? " l " : " r ")"
    }
    if (z && f=="opp") {
        l=term(depth+1)
        return l=="1"?"(0 - @Z(1))":"(0 - " l ")"
    }
    if ((z && f=="succ") || (!z && f=="S")) {
        l=term(depth+1)
        return l=="0" ? "1" : l=="1" ? "2" : "(" numeral(l,z) " + 1)"
    }
    if (z && f=="pred") return "(" term(depth+1) " - 1)"
    if (z && f=="bmod") {
        l=term(depth+1); r=term(depth+1)
        return balanced(l,r)
    }
    if (z && f~/^[ef](div|mod)$/) {
        l=term(depth+1); r=term(depth+1)
        return signedDivision(f,l,r)
    }
    if (z && (f=="div" || f=="modulo")) return fail("floor-division")
    if (f=="tdiv" || f=="tmod") {
        l=term(depth+1); r=term(depth+1)
        if (length(l)+length(r)>384) return fail("total-division")
        # A known zero modulus must not leave a partial C++L operation,
        # even inside an unreachable arm of a conditional.
        if (r=="0") return f=="tmod"?numeral(l,z):numeral("0",z)
        if (f=="tmod" && r!="1" && r!="2") l=numeral(l,z)
        a="(" l (f=="tdiv"?" / ":" % ") r ")"
        if (r=="1" || r=="2" || id=="Nat.eq_zero_of_le_div" ||
            id=="Nat.lt_of_div_eq_zero" || id=="Nat.mod_add_mod_lt") return a
        return "((" r " == 0) ? " (f=="tmod"?l:(z?"@Z(0)":"@N(0)")) " : " a ")"
    }
    a=op[f]
    if (f==(z?"quot":"div")) a="/"
    if (f==(z?"rem":"modulo")) a="%"
    if (!a && f!="iff") return fail("unsupported-" f)
    l=term(depth+1)
    r=term(depth+1)
    if (length(l)+length(r)>980) return fail("size")
    if ((a=="+" || a=="-" || a=="*") && r~/^[012]$/) l=numeral(l,z)
    if (!z && f=="sub" && saturate)
        return "((" l " < " r ") ? @N(0) : (" l " - " r "))"
    if (f=="iff") return "((" l " ==> " r ") && (" r " ==> " l "))"
    if (l==r && a=="==") return fail("reflexive")
    return "(" l " " a " " r ")"
}
function translate(    group,v,args,hyp,goal,ty) {
    for (v in vars) delete vars[v]
    pos=1
    need("forall")
    group=t[pos]=="("
    if (group) pos++
    while (!bad && pos<=count && t[pos]!=":") {
        v=t[pos++]
        ty=type
        if (sub(/@Z$/,"",v)) ty="Z"
        else if (sub(/@nat$/,"",v)) ty="nat"
        if (v !~ /^[a-z][0-9]?$/ || v in vars) return fail("binder")
        vars[v]=1
        if(id~/^Pos\./) hyp=hyp (hyp?" && ":"") "(0 < " v ")"
        args=args (args?", ":"") (ty=="bool"?"bool ":(ty=="Z"?"@Z ":"@N ")) v
    }
    if (!args) return fail("binder")
    need(":"); need(type)
    if (group) need(")")
    while (!bad && t[pos]=="(") {
        pos++; need("_"); need(":")
        hyp=hyp (hyp?" && ":"") term(0)
        need(")")
    }
    need(",")
    if (!z && !saturate && index(hyp," - ")) fail("truncated-subtraction-premise")
    goal=term(0)
    if (pos!=count+1) fail("trailing")
    return "law math_" name "(" args ")" (hyp?" expects (" hyp ")":"") " proves (" goal ");"
}
{
    id=$1
    sub(/:$/,"",id)
    if (id !~ /^(Omega|BN|Pos|GenericBool|GenericNat|GenericInt|Z|Nat|MC|Bool|Nat2Z|Z2Nat|Zabs2Nat)\.[a-zA-Z0-9_]+$/ || length($0)>2048) {
        print id, "signature" > rejected
        next
    }
    saturate=!(id in guarded)
    z=($0~/ : Z[),]/)
    boolean=id~/^(GenericBool|Bool)\./
    type=boolean?"bool":(z?"Z":"nat")
    name=id
    sub(/\./,"_",name)
    sub(/^[^ ]+ /,"")
    gsub(/[(),]/," & ")
    sub(/ +$/,"")
    count=split($0,t," ")
    bad=""
    line=translate()
    if (length(line)>2048) bad="size"
    if (bad) print id, bad > rejected
    else print id "\t" line
}
