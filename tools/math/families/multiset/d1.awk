# D1 prefix tree shared with Vector. Only exact records of the pinned family
# enter this parser. Application children start at 1, the head is child 0.
BEGIN {
    OFS="\t"
    for (i=1;i<256;i++) byte[sprintf("%c",i)]=sprintf("_%02x",i)
    zero="@N(0)"; one="@N(1)"
}
function family_key(name,   i,c,s){
    s="List." tolower(ns) "_"
    for(i=length(ns)+2;i<=length(name);i++){
        c=substr(name,i,1)
        s=s (c~/^[a-zA-Z0-9]$/?c:byte[c])
    }
    return s
}
function reject(code){
    print $3,"decode",code >> "rejected.tsv"
    skip_record()
}
function parse(d,   n,t,k,i,h){
    if(d>90 || pos>=total)reject("depth")
    n=++pos;t=token[n];k=substr(t,1,2)
    op[n]=substr(t,3)
    if(k=="a:"){
        if(t!~/^a:[1-9][0-9]?$/)reject("arity")
        ar[n]=substr(t,3)+0
        for(i=0;i<=ar[n];i++)child[n,i]=parse(d+1)
        h=child[n,0]
        op[n]=op[h]
    }else if(k~/^[phsjl]:$/){
        op[n]=k=="l:"?"lambda":"pi"
        child[n,1]=parse(d+1);child[n,2]=parse(d+1)
    }else if(k=="c:")sub(/@\[.*\]$/,"",op[n])
    else if(k=="v:")op[n]="var"
    else if(k=="u:")op[n]="sort"
    else if(k=="n:")op[n]="literal"
    else reject("syntax")
    return n
}
function arg(n,i){if(!((n,i) in child))reject("arity");return child[n,i]}
function last(n,i){return arg(n,ar[n]-i)}
function slot(n,d,   j){
    if(token[n]!~/^v:[0-9]+$/)reject("reference")
    j=d-substr(token[n],3)
    if(j<1 || j>d)reject("scope")
    return j
}
function ref(n,d,kind,    j){
    j=slot(n,d)
    if(role[j]!=kind)reject("variable-type")
    return kind j
}
function requireOp(n,s){if(op[n]!=s)reject("instance")}
function check(n,s){if(op[n]!=s)reject("type")}
function wrap(x){if(length(x)>2000)reject("size");return "(" x ")"}
function bin(x,s,y){
    if(s=="->" && y~/^contains\(/)y=wrap(y)
    return wrap(x " " s " " y)
}
function neg(x){return wrap("!" x)}
function iff(x,y){
    if(x=="true" || y=="true")return x=="true"?y:x
    if(x=="false" || y=="false")return neg(x=="false"?y:x)
    return bin(bin(x,"->",y),"&&",bin(y,"->",x))
}
function cond(c,x,y){return wrap(c " ? " x " : " y)}
function minus(x,y){return cond(bin(x,"<",y),zero,bin(x,"-",y))}
function minmax(x,y,m){return cond(bin(x,m=="min"?"<":">",y),x,y)}
function quant(q,ty,k,x){return wrap(q " (" ty " " k ") { " x " }")}
function mapValue(m,k,otherwise){
    return cond("contains(" m ", " k ")","at(" m ", " k ")",otherwise)
}
function unsupported(n,   s){
    s=op[n];gsub(/[^a-zA-Z0-9._-]/,"_",s)
    reject("unsupported-" substr(s,1,72))
}
function parameter(ty,k){args=args (args?", ":"") ty " " k}
function premise(p){facts[p]=1;hyp=hyp?bin(hyp,"&&",p):p}
function testCondition(n,d,   x,b){
    x=prop(n,d,0)
    if(x!~/(exists|forall) \(/)return x
    if(d!=outerDepth)reject("nested-test")
    b="test" ++fresh
    parameter("bool",b)
    premise(iff(bin(b,"==","true"),x))
    return b
}
function natural(n,d,    f,x,y,v){
    f=op[n]
    if(f=="var")return ref(n,d,"n")
    if(f=="OfNat.ofNat"){
        check(arg(n,1),"Nat");requireOp(arg(n,3),"instOfNatNat")
        v=token[arg(n,2)]
        if(v!~/^n:[0-9]{1,6}$/)reject("literal")
        return "@N(" substr(v,3) ")"
    }
    if(f=="Nat.succ")return bin(natural(arg(n,1),d),"+",one)
    if(f~/^(HAdd.hAdd|HSub.hSub|HMul.hMul|Min.min|Max.max)$/){
        if(op[arg(n,1)]=="optParam")check(arg(arg(n,1),1),"Nat")
        else check(arg(n,1),"Nat")
        x=natural(last(n,1),d);y=natural(last(n,0),d)
        if(f=="Min.min" || f=="Max.max"){
            requireOp(arg(n,2),f=="Min.min"?"instMinNat":"Nat.instMax")
            return minmax(x,y,substr(f,5))
        }
        v=substr(f,2,3)
        requireOp(arg(n,4),"instH" v);requireOp(arg(arg(n,4),2),"inst" v "Nat")
        return v=="Sub"?minus(x,y):bin(x,v=="Add"?"+":"*",y)
    }
    if(f=="ite")return cond(testCondition(arg(n,2),d),natural(arg(n,4),d),natural(arg(n,5),d))
    return otherNat(n,d)
}
function prop(n,d,top,    f,t,x,y,a,b,j,k,guard,r){
    f=op[n]
    if(f=="pi"){
        t=arg(n,1);k=binder(t,d)
        if(k==""){
            x=prop(t,d,0);role[d+1]="proof"
            y=prop(arg(n,2),d+1,top)
            return bin(x,"->",y)
        }
        if(k~/^(p|f|pf|idx|dep|pair|partial|list|rows|blocks|tuple|pairs|shift|weight|rel)$/ || (k=="m" && withCard))reject("nested-domain")
        guard=constraint;role[d+1]=k
        y=prop(arg(n,2),d+1,top)
        return quant("forall",sortOf[k],k (d+1),guard?bin(guard,"->",y):y)
    }
    if(f=="Exists"){
        t=arg(n,1);a=arg(n,2);check(a,"lambda")
        k=binder(t,d)
        if(k==""){
            x=prop(t,d,0);role[d+1]="proof"
            return bin(x,"&&",prop(arg(a,2),d+1,0))
        }
        if(k~/^(p|f|pf|idx|dep|pair|partial|list|rows|blocks|tuple|pairs|shift|weight|rel)$/ || (k=="m" && withCard))reject("nested-domain")
        guard=constraint;role[d+1]=k
        y=prop(arg(a,2),d+1,0)
        return quant("exists",sortOf[k],k (d+1),guard?bin(guard,"&&",y):y)
    }
    if(f=="Not")return neg(prop(arg(n,1),d,0))
    if(f=="And" || f=="Or" || f=="Iff"){
        x=prop(arg(n,1),d,0);y=prop(arg(n,2),d,0)
        return f=="Iff"?iff(x,y):bin(x,f=="And"?"&&":"||",y)
    }
    if(f=="True" || f=="False")return tolower(f)
    if(f~/^(Eq|Ne|LT.lt|LE.le)$/){
        t=arg(n,1);a=last(n,1);b=last(n,0)
        r=f=="Eq"?"==":(f=="Ne"?"!=":(f=="LT.lt"?"<":"<="))
        if(op[t]=="Nat"){
            if(ar[n]==4)requireOp(arg(n,2),f=="LT.lt"?"instLTNat":"instLENat")
            return bin(natural(a,d),r,natural(b,d))
        }
        if(op[t]=="var" && ar[n]==3 && !ar[t] && !divMode){
            ref(t,d,"T")
            return bin(element(a,d),r,element(b,d))
        }
    }
    return otherProp(n,d,top)
}
function decode(n,   d,t,k,x,goal,name,law){
    args=hyp="";d=0
    delete role;delete facts
    resetFamily()
    while(op[n]=="pi"){
        outerDepth=d
        t=arg(n,1)
        if(op[t]=="sort" && token[t]~/^u:(1|[A-Za-z0-9_]+\+1)$/)k="T"
        else if(substr(token[n],1,2)=="j:")k=instance(t,d)
        else {
            k=binder(t,d)
            if(k==""){
                x=prop(t,d,0)
                premise(x);k="proof"
            }else{
                if(k!="effect")parameter(sortOf[k],k (d+1))
                if(constraint!="")premise(constraint)
            }
        }
        role[++d]=k;n=arg(n,2)
    }
    outerDepth=d
    goal=prop(n,d,1)
    if(goal=="" || args=="")reject("empty")
    name=id;sub(/\./,"_",name)
    law="law math_" name "(" args ")" (hyp?" expects (" hyp ")":"") " proves (" goal ");"
    if(length(law)>2048)reject("size")
    if(law~/trusted|unsafe|axiom/)reject("identifier")
    print "lean",id,law >> "candidates.tsv"
    print id,$3 >> "origins.tsv"
}
NR==FNR { pinned[$3]=$0; next }
{
    if($3=="" || $3~/[[:cntrl:]]/ || seen[$3]++)exit 2
    if(FNR<=offset)next
    if(NF!=7 || $1!="D1" || $2!="lean" || index($3,ns ".")!=1 || length($0)>16384)
        reject("record")
    if(!($3 in pinned) || $0!=pinned[$3])reject("unpinned")
    id=family_key($3)
    delete child;delete ar;delete op
    total=split($5,token," ");pos=0
    root=parse(0)
    if(pos!=total)reject("trailing")
    decode(root)
}
