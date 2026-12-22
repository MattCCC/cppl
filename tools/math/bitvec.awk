# Lean BitVec w at the target width of unsigned. Every operand and
# intermediate operation must have this same width. No signed promotions.
BEGIN {
    FS="\t"
    op["And"]="&"; op["Or"]="|"; op["Xor"]="^"
    op["Add"]="+"; op["Sub"]="-"; op["Mul"]="*"
}
function fail(s){ if(!bad) bad=s; return "" }
function need(x){ if(t[pos++]!=x) fail("type-or-instance") }
function width(){need("v:" (bound-1))}
function vector(){need("a:1");need("c:BitVec");width()}
function inst(name){need("a:1");need("c:" name);width()}
function number(   s){
    s=t[pos++]
    if(s!~/^n:[012]$/) return fail("literal")
    return substr(s,3) "u"
}
function term(depth,  a,b,s,f,n,lit,cls,bit,sign,idx){
    if(depth>26 || bad) return fail("depth")
    s=t[pos++]
    if(s~/^v:[0-9]+$/){
        idx=bound-substr(s,3)
        if(idx<2 || idx>bound || role[idx]!="word") return fail("role")
        return "x" idx
    }
    f=t[pos++]
    if(s=="a:1" && f=="c:BitVec.allOnes"){width();return "(~0u)"}
    if(s=="a:1" && f=="c:BitVec.zero"){width();return "0u"}
    if(s=="a:2" && f=="c:BitVec.ofNat"){
        width();need("a:3");need("c:OfNat.ofNat@[0]");need("c:Nat")
        n=t[pos];lit=number();need("a:1");need("c:instOfNatNat");need(n)
        return lit
    }
    if(s=="a:3" && f=="c:OfNat.ofNat@[0]"){
        vector();n=t[pos];lit=number();need("a:2");need("c:BitVec.instOfNat");width();need(n)
        return lit
    }
    if(s=="a:3" && (f=="c:Neg.neg@[0]" || f=="c:Complement.complement@[0]")){
        vector();sign=(f=="c:Neg.neg@[0]")
        inst(sign?"BitVec.instNeg":"BitVec.instComplement")
        return "(" (sign?"0u - ":"~") term(depth+1) ")"
    }
    if(s!="a:6") return fail("word-operation")
    cls=substr(f,4,index(f,".")-4)
    if(!(cls in op) || f!="c:H" cls ".h" cls "@[0%2C%200%2C%200]") return fail("operator")
    bit=cls~/^(And|Or|Xor)$/
    vector();vector();vector()
    need("a:2");need("c:instH" cls (bit?"Of" cls "Op":"") "@[0]")
    vector();inst("BitVec.inst" cls (bit?"Op":""))
    a=term(depth+1);b=term(depth+1)
    return "(" a " " op[cls] " " b ")"
}
function prop(d,    s,f,a,b,sign){
    if(bad || d>18) return fail("depth")
    s=t[pos++];f=t[pos++]
    if(s=="a:1" && f=="c:Not")return "(!" prop(d+1) ")"
    if(s=="a:3" && f=="c:Eq@[1]" && t[pos]=="u:0"){
        pos++; s="a:2"; f="c:Iff"
    }
    if(s=="a:2" && (f=="c:Or" || f=="c:And" || f=="c:Iff")){
        a=prop(d+1);b=prop(d+1)
        if(length(a)+length(b)>760) return fail("size")
        if(f=="c:Iff") return "((" a " ==> " b ") && (" b " ==> " a "))"
        return "(" a (f=="c:Or"?" || ":" && ") b ")"
    }
    if(s=="a:3" && (f=="c:Eq@[1]" || f=="c:Ne@[1]")){
        vector();sign=f=="c:Eq@[1]"?"==":"!="
    } else if(s=="a:4" && (f=="c:LT.lt@[0]" || f=="c:LE.le@[0]")){
        vector();sign=f=="c:LT.lt@[0]"?"<":"<="
        inst(sign=="<"?"instLTBitVec":"instLEBitVec")
    } else return fail("proposition")
    a=term(0);b=term(0)
    if(a==b) return fail("reflexive")
    return "(" a " " sign " " b ")"
}
function decode(  hyp,goal,a){
    total=split($5,t," ")
    if(t[1]!~/^[phs]:/ || t[2]!="c:Nat")return fail("domain")
    pos=3;bound=1;args=""
    while(!bad && t[pos]~/^[phs]:/){
        pos++
        if(!hyp && t[pos]=="a:1" && t[pos+1]=="c:BitVec"){
            vector();role[++bound]="word"
            args=args (args?", ":"") "unsigned x" bound
        } else {
            a=prop(0)
            hyp=hyp (hyp?" && ":"") a
            role[++bound]="P"
        }
    }
    if(!args)return fail("binder")
    goal=prop(0)
    if(pos!=total+1)return fail("trailing")
    return "law math_BitVec_" id "(" args ")" (hyp?" expects (" hyp ")":"") " proves (" goal ");"
}
{
    if($2!="lean" || $3!~/^BitVec\.[A-Za-z0-9_]+$/ || NF!=7 || $1!="D1") exit 2
    id=substr($3,8);bad=""
    line=decode()
    if(length(line)>2000)bad="size"
    if(bad) print $3,bad > rejected
    else print $3 "\t" line
}
