# Fin n is the natural interval [0,n). Reject unsupported dependent arguments.
BEGIN { FS="\t" }
function fail(r){ if (!bad) bad=r;return "" }
function need(x){ if(t[pos++]!=x) fail("type-or-instance") }
function bin(a,s,b){
    if(length(a)+length(b)>820)return fail("size")
    return "(" a " " s " " b ")"
}
function sorttype(d){
    if(t[pos]=="c:Nat"){pos++;return "Nat"}
    need("a:1");need("c:Fin")
    return term(d+1)
}
function var(    idx,s){
    s=t[pos++];idx=bound-substr(s,3)
    if(s!~/^v:[0-9]+$/ || idx<1 || idx>bound || role[idx]=="proof")return fail("role")
    return role[idx] idx
}
function decision(d,n,   k,f,a,b){
    if(d>22 || bad)return fail("depth")
    if(t[pos]~/^v:/){
        need("v:" (bound-dec))
        if(!dec || premise[dec]!=bin(n,"!=","0"))fail("decision")
        return
    }
    k=t[pos++];f=t[pos++]
    if(k=="a:1" && f=="c:Nat.instNeZeroSucc"){
        a=term(d+1)
        if(n!=bin(a,"+","1") && !(a~/^[01]$/ && n==a+1))fail("decision")
    }else if(k=="a:3" && f=="c:instNeZeroNatHAdd_1"){
        a=term(d+1);b=term(d+1);decision(d+1,b)
        if(n!=bin(a,"+",b))fail("decision")
    }else fail("decision")
}
function proof(expected,   token,k){
    token=t[pos++];k=bound-substr(token,3)
    if(token!~/^v:[0-9]+$/ || k<1 || k>bound || role[k]!="proof" || premise[k]!=expected)
        fail("bound-proof")
}
function term(d,  k,f,a,b,ty,c,n,inst,cls,op,x){
    if(d>22 || bad)return fail("depth")
    if(t[pos]~/^v:/)return var()
    k=t[pos++];f=t[pos++]
    if(k=="a:1" && f=="c:Nat.succ")return bin(term(d+1),"+","1")
    if(k=="a:1" && f=="c:Fin.last")return term(d+1)
    if(k=="a:4" && f=="c:Fin.cast"){
        a=term(d+1);b=term(d+1)
        proof(bin(a,"==",b))
        return term(d+1)
    }
    if(k=="a:3" && f=="c:Fin.ofNat"){
        n=term(d+1);decision(d+1,n)
        return bin(term(d+1),"%",n)
    }
    if(k=="a:3" && (f=="c:Nat.cast@[0]" || f=="c:Neg.neg@[0]")){
        n=sorttype(d+1)
        if(n=="Nat")return fail("domain")
        if(f=="c:Nat.cast@[0]"){
            need("a:2");need("c:Fin.NatCast.instNatCast")
            if(term(d+1)!=n)return fail("bound")
            decision(d+1,n)
            return bin(term(d+1),"%",n)
        }
        need("a:1");need("c:Fin.neg")
        if(term(d+1)!=n)return fail("bound")
        a=term(d+1)
        return "(" bin(a,"==","0") " ? @N(0) : " bin(n,"-",a) ")"
    }
    if(k=="a:3" && f~/^c:Fin\.(succAbove|predAbove|natAdd|addNat)$/){
        n=term(d+1);a=term(d+1);b=term(d+1)
        if(f=="c:Fin.succAbove")
            return "(" bin(b,"<",a) " ? " b " : " bin(b,"+","1") ")"
        if(f=="c:Fin.predAbove")
            return "(" bin(a,"<",b) " ? " bin(b,"-","1") " : " b ")"
        return bin(a,"+",b)
    }
    if(k=="a:3" && f~/^c:Fin\.(pred|castPred|mk)$/){
        n=term(d+1);a=term(d+1)
        if(f=="c:Fin.mk")proof(bin(a,"<",n))
        else proof(bin(a,"!=",(f=="c:Fin.pred"?"0":n)))
        return f=="c:Fin.pred"?bin(a,"-","1"):a
    }
    if(k=="a:4" && f=="c:Fin.castLE"){
        a=term(d+1);b=term(d+1)
        proof(bin(a,"<=",b))
        return term(d+1)
    }
    if(k=="a:2" && f~/^c:Fin\.(val|rev|succ|castSucc)$/){
        n=term(d+1);a=term(d+1)
        if(f=="c:Fin.rev")return bin(n,"-",bin(a=="0"?"@N(0)":a,"+","1"))
        if(f=="c:Fin.succ")return bin(a,"+","1")
        return a
    }
    if(k=="a:3" && f=="c:OfNat.ofNat@[0]"){
        ty=sorttype(d+1);n=t[pos++]
        if(n!~/^n:[012]$/)return fail("literal")
        if(ty=="Nat"){need("a:1");need("c:instOfNatNat");need(n);return substr(n,3)}
        need("a:3");need("c:Fin.instOfNat")
        if(term(d+1)!=ty) return fail("bound")
        decision(d+1,ty);need(n)
        return n=="n:0"?"0":bin("@N(" substr(n,3) ")","%",ty)
    }
    if(k!="a:6")return fail("term")
    cls=substr(f,4,3)
    if(cls!~/^(Add|Sub|Mul|Mod)$/ || f!="c:H" cls ".h" cls "@[0%2C%200%2C%200]")return fail("operation")
    ty=sorttype(d+1)
    if(ty!=sorttype(d+1) || ty!=sorttype(d+1))return fail("type")
    need("a:2");need("c:instH" cls "@[0]")
    if(ty!=sorttype(d+1))return fail("type")
    if(ty=="Nat")need(cls=="Mod"?"c:Nat.instMod":"c:inst" cls "Nat")
    else {
        if(cls!="Add" && cls!="Mul" && cls!="Sub")return fail("finite-operation")
        need("a:1");need("c:Fin.inst" cls)
        if(term(d+1)!=ty)return fail("bound")
    }
    a=term(d+1);b=term(d+1)
    op=(cls=="Add"?"+":(cls=="Mul"?"*":(cls=="Sub"?"-":"%")))
    x=bin(a,op,b)
    if(ty!="Nat" && cls=="Sub")x=bin(bin(ty,"-",b),"+",a)
    if(ty!="Nat")return bin(x,"%",ty)
    if(cls=="Sub")return "(" bin(a,"<",b) " ? @N(0) : " x ")"
    if(cls=="Mod")return "(" bin(b,"==","0") " ? " a " : " x ")"
    return x
}
function prop(d,    k,f,a,b,ty,op,cls,x,ex){
    if(d>22 || bad)return fail("depth")
    k=t[pos++]
    ex=(k=="a:2" && t[pos]=="c:Exists@[1]")
    if(ex || k~/^[phs]:/){
        if(ex)pos++
        if(t[pos]=="c:Nat" || (t[pos]=="a:1" && t[pos+1]=="c:Fin")){
            ty=sorttype(d+1)
            if(ex){
                if(t[pos++]!~/^l:/ || sorttype(d+1)!=ty)return fail("quantifier")
            }
            role[++bound]="w";x="w" bound
            a=prop(d+1);bound--
            if(ty!="Nat")a=bin(bin(x,"<",ty),ex?"&&":"==>",a)
            return "(" (ex?"exists":"forall") " (@N " x ") { " a " })"
        }
        if(ex)return fail("quantifier")
        a=prop(d+1);role[++bound]="proof";premise[bound]=a
        b=prop(d+1);bound--
        return bin(a,"==>",b)
    }
    f=t[pos++]
    if(k=="a:1" && f=="c:Not")return "(!" prop(d+1) ")"
    if(k=="a:3" && f=="c:Eq@[1]" && t[pos]=="u:0"){
        pos++; k="a:2"; f="c:Iff"
    }
    if(k=="a:2" && f~/^c:(And|Or|Iff)$/){
        a=prop(d+1);b=prop(d+1)
        if(a==b)return fail("reflexive")
        if(f=="c:Iff")return bin(bin(a,"==>",b),"&&",bin(b,"==>",a))
        return bin(a,(f=="c:And"?"&&":"||"),b)
    }
    if(k=="a:4" && (f=="c:LT.lt@[0]" || f=="c:LE.le@[0]")){
        ty=sorttype(d+1)
        cls=substr(f,3,2)
        if(ty=="Nat")need("c:inst" cls "Nat")
        else{
            need("a:1");need("c:inst" cls "Fin")
            if(term(d+1)!=ty)return fail("bound")
        }
        op=cls=="LT"?"<":"<="
    }else if(k=="a:3" && (f=="c:Eq@[1]" || f=="c:Ne@[1]")){
        ty=sorttype(d+1)
        op=f=="c:Eq@[1]"?"==":"!="
    }else return fail("proposition")
    a=term(d+1);b=term(d+1)
    if(a==b)return fail("reflexive")
    return bin(a,op,b)
}
function decode(  hyp,k,a,goal,ty,x){
    total=split($5,t," ")
    if(t[1]!~/^[phs]:/ || t[2]!="c:Nat")return fail("domain")
    pos=1;bound=0;args="";dec=0
    while(!bad && t[pos]~/^[phsj]:/){
        k=t[pos++]
        if(k~/^j:/){
            if(dec)return fail("instance")
            need("a:3");need("c:NeZero@[0]");need("c:Nat")
            need("a:2");need("c:Zero.ofOfNat0@[0]");need("c:Nat")
            need("a:1");need("c:instOfNatNat");need("n:0")
            a=bin(term(0),"!=","0");dec=bound+1
        }else if(t[pos]=="c:Nat" || (t[pos]=="a:1" && t[pos+1]=="c:Fin")){
            ty=sorttype(0)
            role[++bound]=ty=="Nat"?"n":"i"
            x=role[bound] bound
            args=args (args?", ":"") "@N " x
            if(ty!="Nat")hyp=hyp (hyp?" && ":"") bin(x,"<",ty)
            continue
        }else a=prop(0)
        hyp=hyp (hyp?" && ":"") a
        role[++bound]="proof";premise[bound]=a
    }
    goal=prop(0)
    if(pos!=total+1)return fail("trailing")
    if(index(hyp,goal))return fail("repeated")
    return "law math_Fin_" id "(" args ")" (hyp?" expects (" hyp ")":"") " proves (" goal ");"
}
{
    if($2!="lean" || $3!~/^Fin\.[A-Za-z0-9_]+$/ || NF!=7 || $1!="D1") exit 2
    id=substr($3,5);bad=""
    line=decode()
    if(length(line)>1700)bad="size"
    if(bad)print $3,bad > rejected
    else print $3 "\t" line
}
