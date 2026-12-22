# Alternate proof presentation for total scalar and set predicates.
# Input and output have two columns (ID, generated Law). The declaration
# prefix including all premises is copied verbatim. Check the final text,
# not a second rendering of the input tree, for Boolean equivalence.
BEGIN {
    FS=OFS="\t"
    if(!trial) {
        while((getline key < manifest)>0)
            if(key!~/^(Set|GenericSet|Finset|GenericInt|GenericNat|GenericBool|Bool|BitVec|Nat|Z|Pos)\.[a-zA-Z0-9_]+$/ || enabled[key]++)exit 2
        close(manifest)
        if(!length(enabled))exit 2
    }
}
function fail(why){if(!bad)bad=why;return 0}
function take(w){if(tok[pos++]!=w)fail("expected " w)}
function node(op,l,r,x,    i){
    i=++count;kind[i]=op;left[i]=l;right[i]=r;third[i]=x
    return i
}
function atom(text,    k){
    if(!(text in mask)){
        if(length(mask)>=8)return fail("atom limit")
        k=length(mask)
        mask[text]=2^k
    }
    return node("atom",text)
}
# Only total arithmetic. Natural subtraction and variable divisors are
# deliberately outside this grammar. A failed lookahead consumes nothing.
function scalar(d,    s,l,r,op){
    if(d>32 || pos>n)return ""
    s=tok[pos++]
    if(type[s]=="unsigned" || s=="0u")return s
    if(s=="(" && tok[pos]=="~0u" && tok[pos+1]==")"){
        pos+=2;return "(~0u)"
    }
    if(type[s]=="@Z" || type[s]=="@N" || s~/^[012]$/)return s
    if(s=="@Z" || s=="@N"){
        if(tok[pos++]!="(")return ""
        l=tok[pos++]
        if(l!~/^[012]$/ || tok[pos++]!=")")return ""
        return s "(" l ")"
    }
    if(s!="(")return ""
    # Absolute value on mathematical integers only. Keep the entire
    # expression inside its comparison atom.
    if(tok[pos]=="(" && type[tok[pos+1]]=="@Z"){
        l=tok[pos+1]
        r=tok[pos]
        for(op=1;op<14;op++)r=r " " tok[pos+op]
        if(r=="( " l " < 0 ) ? ( 0 - " l " ) : " l " )"){
            pos+=14
            return "((" l " < 0) ? (0 - " l ") : " l ")"
        }
    }
    l=scalar(d+1)
    if(l=="")return ""
    op=tok[pos++]
    if((op=="&" || op=="|") && type[l]=="unsigned"){
        r=tok[pos++]
        if(type[r]!="unsigned" || tok[pos++]!=")")return ""
        return "(" l " " op " " r ")"
    }
    if(op!="+" && op!="*" && op!="%" && op!="/" && !(op=="-" && signedOnly))return ""
    r=scalar(d+1)
    if(r=="" || ((op=="%" || op=="/") && r!="2") || tok[pos++]!=")")return ""
    return "(" l " " op " " r ")"
}
function parse(d,    t,l,r,op,s,e,beginAt){
    if(bad || d>48 || pos>n)return fail("depth")
    t=tok[pos++]
    if(t=="true" || t=="false")return node(t)
    if(type[t]=="bool")return atom(t)
    if(t=="contains"){
        take("(");s=tok[pos++];take(",");e=tok[pos++];take(")")
        if(type[s]!="@Set<@Z>" || type[e]!="@Z")return fail("membership")
        return atom("contains(" s ", " e ")")
    }
    if(t!="(")return fail("unexpected atom")
    if(tok[pos]=="!"){
        pos++;l=parse(d+1);take(")")
        return node("!",l)
    }
    beginAt=pos
    l=scalar(d+1)
    if(l!=""){
        op=tok[pos++];r=scalar(d+1);take(")")
        if(op!~/^(==|!=|<|>|<=|>=)$/ || r=="")return fail("integer relation")
        return atom("(" l " " op " " r ")")
    }
    pos=beginAt
    l=parse(d+1)
    if(bad)return 0
    op=tok[pos++]
    if(op==")")return l
    if(op!="==" && op!="!=" && op!="==>" && op!="&&" && op!="||" && op!="?")
        return fail("operator")
    r=parse(d+1)
    if(op=="?"){
        take(":");e=parse(d+1)
    }
    take(")")
    return node(op,l,r,e)
}
function readTree(text,   root){
    gsub(/==>|&&|\|\||==|!=|[(),!?:]/," & ",text)
    n=split(text,tok," ");pos=1
    root=parse(0)
    if(pos!=n+1)return fail("trailing input")
    return root
}
function emit(i,    op,a,b,l,r){
    op=kind[i];l=left[i];r=right[i]
    if(op=="atom")return l
    if(op=="true" || op=="false")return op
    a=emit(l)
    if(op=="!")return "(!" a ")"
    b=emit(r)
    if(op=="&&" && kind[l]=="==>" && kind[r]=="==>" &&
       emit(left[l])==emit(right[r]) && emit(right[l])==emit(left[r]))
        return "(" emit(left[l]) " == " emit(right[l]) ")"
    if(op=="==>")return "((!" a ") || " b ")"
    if(op=="&&")return "(" a " ? " b " : false)"
    if(op=="||")return "(" a " ? true : " b ")"
    if(op=="?")return "(" a " ? " b " : " emit(third[i]) ")"
    return "(" a " " op " " b ")"
}
function value(i,bits,    op,a,b){
    op=kind[i]
    if(op=="atom")return int(bits/mask[left[i]])%2
    if(op=="true" || op=="false")return op=="true"
    a=value(left[i],bits)
    if(op=="!")return !a
    b=value(right[i],bits)
    if(op=="?")return a?b:value(third[i],bits)
    if(op=="==>")return !a || b
    if(op=="&&")return a && b
    if(op=="||")return a || b
    if(op=="==")return a==b
    if(op=="!=")return a!=b
    return fail("truth table")
}
function rewrite(law,    start,head,tail,params,i,num,f,p,q,p2,newGoal,bits,out){
    delete type;delete mask
    count=0;bad="";signedOnly=(index(law,"@N(")==0)
    if(!match(law,/ proves \(/) || substr(law,length(law)-1)!=");")return fail("declaration")
    start=RSTART+RLENGTH
    head=substr(law,1,start-1)
    tail=substr(law,start,length(law)-start-1)
    params=head
    sub(/^[^(]*\(/,"",params);sub(/\).*/,"",params)
    num=split(params,f,/, /)
    for(i=1;i<=num;i++){
        if(split(f[i],p," ")!=2 || p[1]!~/^(@Z|@N|bool|unsigned|@Set<@Z>)$/ ||
            p[2]!~/^(item|[a-z][0-9]*)$/ || (p[2] in type))return fail("parameter")
        if(p[1]!="@Z")signedOnly=0
        type[p[2]]=p[1]
    }
    q=readTree(tail)
    if(bad)return 0
    newGoal=emit(q)
    out=head newGoal ");"
    if(length(out)>2048)return fail("size")
    p2=readTree(newGoal)
    if(bad)return 0
    for(bits=0;bits<2^length(mask);bits++)
        if(value(q,bits)!=value(p2,bits))return fail("truth table mismatch")
    return out
}
{
    if(NF!=2)exit 2
    if(!trial && !($1 in enabled)){print;next}
    result=rewrite($2)
    if(bad){
        if(trial && bad!="truth table mismatch")next
        print $1,bad > "/dev/stderr";exit 2
    }
    if(!trial || result!=$2)print $1,result
}
