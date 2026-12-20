# Lean Option laws at integer-valued partial map lookups. Each option
# parameter is an independent map and key. Never evaluate an absent payload.
BEGIN { FS="\t" }
function fail(reason){ if(!bad)bad=reason;return "" }
function need(x){ if(t[pos++]!=x)fail("type-or-instance") }
function bin(a,s,b){
    if(s=="&&" && a=="true")return b
    if(s=="&&" && a=="false")return "false"
    if(s=="||" && a=="false")return b
    if(s=="||" && a=="true")return "true"
    if((s=="||" && b=="false") || (s=="&&" && b=="true"))return a
    if(length(a)+length(b)>820)return fail("size")
    if(s=="->" && b~/^contains\(/)b="(" b ")"
    return "(" a " " s " " b ")"
}
function choose(c,a,b){
    if(c=="true")return a
    if(c=="false")return b
    if(length(c)+length(a)+length(b)>820)return fail("size")
    return "(" c " ? " a " : " b ")"
}
function slot(token,shift,    i){
    if(token!~/^v:(0|[1-9][0-9]*)$/)return 0
    i=bound+shift-substr(token,3)
    return i>0 && i<=bound?i:0
}
function typeAt(token,shift,    i){
    i=slot(token,shift)
    return i && role[i]=="T"?i:0
}
function typeArg(   i){
    i=typeAt(t[pos++])
    if(!i)fail("carrier")
    return i
}
function lo(i){
    if(!level[i])fail("universe")
    return "@[" level[i] "]"
}
function hi(i){return "@[" sortLevel[i] "]"}
function pair(i,j){
    if(!level[i] || !level[j])fail("universe")
    return "@[" level[i] "%2C%20" level[j] "]"
}
function sortPair(i,j){return "@[" sortLevel[i] "%2C%20" sortLevel[j] "]"}
function ref(k,i,j,    r){
    r=slot(t[pos++])
    if(!r || role[r]!=k || domain[r]!=i || codomain[r]!=j)return fail("role")
    return k r
}
function some(p,v){
    present[++num]=p;val[num]=v
    return num
}
function containsKey(m,x){return "contains(" m ", " x ")"}
function readKey(m,x){return "at(" m ", " x ")"}
# Total functions on the carrier are specialized to maps extended by the
# identity. Partial functions retain failure when their key is absent.
function apply(m,x,    at){
    if(bad)return ""
    while(match(m,/:[^:]+$/)){
        at=RSTART
        x=apply(substr(m,at+1),x)
        m=substr(m,1,at-1)
    }
    if(length(x)>235)return fail("size")
    return choose(containsKey(m,x),readKey(m,x),x)
}
function mapping(i,j,d,    f,m,l,r){
    if(bad || d>8)return fail("composition-depth")
    if(t[pos]~/^v:/)return ref("f",i,j)
    if(t[pos++]!="a:5")return fail("composition")
    f=t[pos++]
    if(typeArg()!=i)return fail("domain")
    m=typeArg()
    if(typeArg()!=j || f!="c:Function.comp@[" sortLevel[i] "%2C%20" sortLevel[m] "%2C%20" sortLevel[j] "]")
        return fail("composition")
    l=mapping(m,j,d+1);r=mapping(i,m,d+1)
    return l ":" r
}
function relation(k,f,top,    i,j,m,n,h,x,y,a,b,opName){
    i=typeArg();x="arg" ++fresh;y="arg" ++fresh
    if(k=="a:2" && f=="c:Function.Involutive" hi(i)){
        m=mapping(i,i,0)
        a=bin(apply(m,apply(m,x)),"==",x)
    }else if(k=="a:3" && f~/^c:Function\.Commute@/){
        if(f!="c:Function.Commute" lo(i))return fail("universe")
        m=mapping(i,i,0);n=mapping(i,i,0)
        a=bin(apply(m,apply(n,x)),"==",apply(n,apply(m,x)))
    }else{
        j=typeArg()
        if(k=="a:3" && f~/^c:Function\.(Injective|Surjective|Bijective)@/){
            opName=substr(f,1,index(f,"@")-1)
            if(f!=opName sortPair(i,j))return fail("universe")
            m=mapping(i,j,0)
            a=bin(bin(apply(m,x),"==",apply(m,y)),"->",bin(x,"==",y))
            if(top && opName=="c:Function.Injective"){
                points=", @Z " x ", @Z " y
                return a
            }
            a="(forall (@Z " x ") { (forall (@Z " y ") { " a " }) })"
            b="(exists (@Z " x ") { " bin(apply(m,x),"==",y) " })"
            if(top && opName=="c:Function.Surjective"){
                points=", @Z " y
                return b
            }
            b="(forall (@Z " y ") { " b " })"
            if(opName=="c:Function.Injective")return a
            if(opName=="c:Function.Surjective")return b
            return bin(a,"&&",b)
        }
        if(k=="a:4" && (f=="c:Function.LeftInverse" sortPair(i,j) ||
                         f=="c:Function.RightInverse" sortPair(i,j))){
            m=mapping(j,i,0);n=mapping(i,j,0)
            a=f~/LeftInverse/?apply(m,apply(n,x)):apply(n,apply(m,x))
            a=bin(a,"==",x)
        }else if(k=="a:5" && f=="c:Function.Semiconj" pair(i,j)){
            m=mapping(i,j,0);n=mapping(i,i,0);h=mapping(j,j,0)
            a=bin(apply(m,apply(n,x)),"==",apply(h,apply(m,x)))
        }else return fail("function-relation")
    }
    if(top){points=", @Z " x;return a}
    return "(forall (@Z " x ") { " a " })"
}
function lookup(m,x){
    if(length(x)>350)return fail("size")
    return some(containsKey(m,x),readKey(m,x))
}
function eqOpt(a,b,    p,q,e){
    p=present[a];q=present[b]
    if(p==q && val[a]==val[b])return fail("reflexive")
    if(p=="false")return q=="true"?"false":"(!" q ")"
    if(q=="false")return p=="true"?"false":"(!" p ")"
    e=bin(val[a],"==",val[b])
    if(p=="true" && q=="true")return e
    if(p=="true")return bin(q,"&&",e)
    if(q=="true")return bin(p,"&&",e)
    if(p==q)return choose(p,e,"true")
    return choose(p,bin(q,"&&",e),"(!" q ")")
}
function element(i,d,    k,f,a,b,j,m){
    if(bad || d>16)return fail("depth")
    if(t[pos]~/^v:/)return ref("x",i)
    k=t[pos++];f=t[pos++]
    if(k=="a:1" && f~/^v:/){
        pos--;j=domain[slot(f)]
        m=ref("f",j,i)
        return apply(m,element(j,d+1))
    }
    if(k=="a:3" && f=="c:Option.getD" lo(i)){
        if(typeArg()!=i)return fail("carrier")
        a=option(i,d+1);b=element(i,d+1)
        return choose(present[a],val[a],b)
    }
    return fail("element")
}
function option(i,d,    k,f,a,b,j,m,x,c,r){
    if(bad || d>16)return fail("depth")
    if(t[pos]~/^v:/){
        m=ref("m",i)
        return lookup(m,"k" substr(m,2))
    }
    k=t[pos++];f=t[pos++]
    if(k=="a:1" && f~/^v:/){
        pos--;j=domain[slot(f)]
        m=ref("g",j,i)
        return lookup(m,element(j,d+1))
    }
    j=typeArg()
    if(k=="a:4" && (f=="c:Option.map" pair(j,i) || f=="c:Option.bind" pair(j,i))){
        if(typeArg()!=i)return fail("carrier")
        if(f=="c:Option.map" pair(j,i)){
            m=mapping(j,i,0);a=option(j,d+1)
            return some(present[a],apply(m,val[a]))
        }
        a=option(j,d+1);m=ref("g",j,i)
        b=lookup(m,val[a])
        return some(bin(present[a],"&&",present[b]),val[b])
    }
    if(i!=j)return fail("carrier")
    if(k=="a:1" && f=="c:Option.none" lo(i))return some("false","@Z(0)")
    if(k=="a:2" && f=="c:Option.some" lo(i))return some("true",element(i,d+1))
    if(k=="a:3" && f=="c:Option.guard" lo(i)){
        m=ref("p",i);x=element(i,d+1)
        return some(containsKey(m,x),x)
    }
    if(k=="a:3" && f=="c:Option.filter" lo(i)){
        m=ref("p",i);a=option(i,d+1)
        return some(bin(present[a],"&&",containsKey(m,val[a])),val[a])
    }
    if(k=="a:3" && f=="c:Option.or" lo(i)){
        a=option(i,d+1);b=option(i,d+1)
        return some(bin(present[a],"||",present[b]),choose(present[a],val[a],val[b]))
    }
    return fail("option")
}
function boolean(d,    k,f,i,a,m,x){
    if(bad || d>16)return fail("depth")
    k=t[pos++]
    if(k=="c:Bool.true" || k=="c:Bool.false")return substr(k,8)
    f=t[pos++]
    if(k=="a:1" && f=="c:Bool.not")return "(!" boolean(d+1) ")"
    if(k=="a:1" && f~/^v:/){
        pos--;i=domain[slot(f)];m=ref("p",i)
        return containsKey(m,element(i,d+1))
    }
    if(k=="a:2" && (f=="c:Bool.and" || f=="c:Bool.or")){
        a=boolean(d+1)
        return bin(a,(f=="c:Bool.and"?"&&":"||"),boolean(d+1))
    }
    i=typeArg()
    if(k=="a:2" && (f=="c:Option.isSome" lo(i) || f=="c:Option.isNone" lo(i))){
        a=option(i,d+1)
        return f=="c:Option.isSome" lo(i)?present[a]:"(!" present[a] ")"
    }
    if(k=="a:3" && (f=="c:Option.all" lo(i) || f=="c:Option.any" lo(i))){
        m=ref("p",i);a=option(i,d+1)
        x=containsKey(m,val[a])
        return f=="c:Option.all" lo(i)?bin("(!" present[a] ")","||",x):bin(present[a],"&&",x)
    }
    return fail("boolean")
}
function proposition(d,top,    k,f,i,a,b,x,op){
    if(bad || d>16)return fail("depth")
    k=t[pos++]
    if(k~/^[phs]:/){
        i=typeAt(t[pos])
        if(i){
            pos++;bind("x",i);x="x" bound
            a=proposition(d+1);bound--
            return "(forall (@Z " x ") { " a " })"
        }
        a=proposition(d+1);bind("proof")
        b=proposition(d+1);bound--
        return bin("(!" a ")","||",b)
    }
    f=t[pos++]
    if(k=="a:1" && f=="c:Not")return "(!" proposition(d+1) ")"
    if(f~/^c:Function\./)return relation(k,f,top)
    if(k=="a:2" && f~/^c:(Or|And|Iff)$/){
        a=proposition(d+1);b=proposition(d+1)
        if(a==b)return fail("reflexive")
        if(f=="c:Iff"){
            if(index(a b," ? ") && (a b)!~/\((forall|exists) /)return bin(a,"==",b)
            return bin(bin(a,"->",b),"&&",bin(b,"->",a))
        }
        return bin(a,(f=="c:And"?"&&":"||"),b)
    }
    if(k=="a:2" && f~/^c:Exists@/){
        i=typeArg()
        if(f!="c:Exists" hi(i) || t[pos++]!~/^l:/ || typeArg()!=i)return fail("witness")
        bind("x",i);x="x" bound
        a=proposition(d+1);bound--
        return "(exists (@Z " x ") { " a " })"
    }
    if(k=="a:5" && f~/^c:Membership\.mem@/){
        i=typeArg()
        if(f!="c:Membership.mem" pair(i,i))return fail("membership")
        need("a:1");need("c:Option" lo(i))
        if(typeArg()!=i)return fail("carrier")
        need("a:1");need("c:Option.instMembership" lo(i))
        if(typeArg()!=i)return fail("carrier")
        a=option(i,d+1);x=element(i,d+1)
        return bin(present[a],"&&",bin(val[a],"==",x))
    }
    if(k!="a:3" || f!~/^c:(Eq|Ne)@/)return fail("proposition")
    op=f~/^c:Eq@/?"==":"!="
    if(t[pos]=="c:Bool"){
        if(f!="c:Eq@[1]" && f!="c:Ne@[1]")return fail("universe")
        pos++;a=boolean(d+1);b=boolean(d+1)
        if(a==b)return fail("reflexive")
        if(b=="true" || b=="false")return (b=="true")==(op=="==")?a:"(!" a ")"
        return bin(a,op,b)
    }
    if(t[pos]=="a:1"){
        pos++;x=t[pos++];i=typeArg()
        if(x!="c:Option" lo(i) || f!="c:" substr(f,3,2) hi(i))return fail("option-type")
        a=option(i,d+1);b=option(i,d+1);x=eqOpt(a,b)
        return op=="=="?x:"(!" x ")"
    }
    i=typeArg()
    if(f!="c:" substr(f,3,2) hi(i))return fail("universe")
    a=element(i,d+1);b=element(i,d+1)
    if(a==b)return fail("reflexive")
    return bin(a,op,b)
}
function bind(k,i,j){
    role[++bound]=k;domain[bound]=i;codomain[bound]=j
}
function decode(    args,hyp,i,j,k,a,b,goal,levels,base,lvl){
    if(length($5)>12288)return fail("size")
    delete role;delete domain;delete codomain;delete level;delete sortLevel
    delete present;delete val;delete t
    total=split($5,t," ");pos=1;num=bound=fresh=0
    while(!bad && t[pos]~/^[phs]:/){
        pos++
        if(t[pos]~/^u:[a-zA-Z_][a-zA-Z0-9_]*(\+1)?$/){
            bind("T");sortLevel[bound]=substr(t[pos],3)
            level[bound]=t[pos]~/\+1$/?substr(t[pos],3,length(t[pos])-4):""
            base=level[bound]?level[bound]:sortLevel[bound]
            lvl=level[bound]?0:1
            if((base in levels) && levels[base]!=lvl)return fail("universe-conflict")
            levels[base]=lvl
            pos++;continue
        }
        i=typeAt(t[pos]);j=0
        if(i){pos++;k="x"}
        else if(t[pos]=="a:1" && t[pos+1]~/^c:Option@/){
            pos++;a=t[pos++];i=typeArg()
            if(a!="c:Option" lo(i))return fail("universe")
            k="m"
        }else if(t[pos]~/^p:/ && typeAt(t[pos+1]) && (typeAt(t[pos+2],1) ||
                 t[pos+2]=="c:Bool" || (t[pos+2]=="a:1" && t[pos+3]~/^c:Option@/))){
            pos++;i=typeArg()
            if(t[pos]=="c:Bool"){pos++;k="p"}
            else if(t[pos]=="a:1"){
                pos++;a=t[pos++];j=typeAt(t[pos++],1)
                if(!j || a!="c:Option" lo(j))return fail("function")
                k="g"
            }else{j=typeAt(t[pos++],1);k="f"}
        }else{
            a=proposition(0)
            hyp=hyp?bin(hyp,"&&",a):a
            bind("proof");continue
        }
        bind(k,i,j)
        args=args (args?", ":"") (k=="x"?"@Z ":(k=="p"?"@Set<@Z> ":"@Map<@Z,@Z> ")) k bound
        if(k=="m")args=args ", @Z k" bound
    }
    if(!args || role[1]!="T")return fail("binder")
    # Only an entire universally quantified conclusion can be exposed
    # as law parameters. Keep premise scopes and existential witnesses.
    points=""
    goal=proposition(0,1)
    args=args points
    if(pos!=total+1)return fail("trailing")
    if(goal=="true" || goal=="false")return fail("constant")
    return "law math_" name "(" args ")" (hyp?" expects (" hyp ")":"") " proves (" goal ");"
}
{
    if($1!="D1" || NF!=7 || $2!="lean" || $3!~/^(Function|Option)\.[A-Za-z0-9_]+$/)exit 2
    bad="";name=$3;sub(/\./,"_",name)
    line=decode()
    if(length(line)>2000)bad="size"
    if(bad)print $3,bad > rejected
    else print $3 "\t" line
}
