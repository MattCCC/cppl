# D1 adapter for the standard finite dictionaries. Restrict key and value
# types to Int with its standard BEq, Hashable and compare. Never interpret
# equality of non-extensional implementations as extensional equality.
function fail(why){ if(!bad)bad=why;return "" }
function need(x){ if(t[pos++]!=x)fail("type-or-instance") }
function slot(shift,   s){
    s=t[pos++]
    if(s!~/^v:(0|[1-9][0-9]*)$/)return fail("reference")
    return n+shift-substr(s,3)
}
function ref(i,shift){ if(!i || slot(shift)!=i)fail("slot") }
function binder(){ if(t[pos++]!~/^[phsj]:/)fail("binder");n++ }
function add(k,ty,    name){
    name=k n;role[n]=k
    args=args (args?", ":"") ty " " name
    return name
}
function variable(k,    i){
    i=slot()
    if(i<=0 || role[i]!=k)return fail("role")
    return k i
}
function op(name){ return ns "." name level }
function fixed(shift){
    ref(1,shift)
    if(map)ref(2,shift)
    ref(cmp,shift)
    if(hash)ref(cmp+1,shift)
}
function collection(shift){
    need("a:" base);need(ns level);fixed(shift)
}
function evidence(shift){
    if(ext){
        ref(law,shift)
        if(hash)ref(hashLaw,shift)
    }
}
function memInst(shift){
    need("a:" full)
    need(op(!ext?"instMembership":hash?"instMembershipOfEquivBEqOfLawfulHashable":"instMembershipOfTransCmp"))
    fixed(shift);evidence(shift)
}
function params(a,count){
    if(a!="a:" (full+count))fail("arity")
    fixed();evidence()
}
function bin(x,s,y){
    if(length(x)+length(y)>1450)return fail("size")
    if(s=="&&" && x=="true")return y
    if(s=="&&" && y=="true")return x
    if(s=="&&" && x=="false")return "false"
    if(s=="||" && x=="false")return y
    if(s=="||" && y=="false")return x
    if(s=="->" && y~/^contains\(/)y="(" y ")"
    return "(" x " " s " " y ")"
}
function neg(x){
    return x=="true"?"false":x=="false"?"true":"(!" x ")"
}
function iff(x,y){
    if(x=="true")return y
    if(y=="true")return x
    if(x=="false")return neg(y)
    if(y=="false")return neg(x)
    return bin(bin(x,"->",y),"&&",bin(y,"->",x))
}
function choose(c,x,y){
    if(c=="true")return x
    if(c=="false")return y
    if(length(c)+length(x)+length(y)>1200)return fail("size")
    return "(" c " ? " x " : " y ")"
}
function pair(p,v){ present[++count]=p;val[count]=v;return count }
function readAt(m,x,   p,v){
    p=present[m];v=val[m]
    gsub(/KEY/,x,p);gsub(/KEY/,x,v)
    return pair(p,v)
}
function testAt(p,x,y){
    if(!map)return "contains(" p ", " x ")"
    return bin("contains(" p ", " x ")","&&","contains(at(" p ", " x "), " y ")")
}
function same(a,b,    p,q,v){
    p=present[a];q=present[b]
    if(p=="false")return neg(q)
    if(q=="false")return neg(p)
    v=bin(val[a],"==",val[b])
    if(q=="true")return bin(p,"&&",v)
    if(p=="true")return bin(q,"&&",v)
    return choose(p,choose(q,v,"false"),neg(q))
}
function dict(d,   a,f,m,x,y,p,q){
    if(bad || d>18)return fail("depth")
    if(t[pos]~/^v:/){
        x=variable("m")
        return pair("contains(" x ", KEY)",map?"at(" x ", KEY)":"KEY")
    }
    a=t[pos++];f=t[pos++]
    if(a=="a:2" && f=="c:EmptyCollection.emptyCollection@[" height "]"){
        collection();need("a:" base);need(op("instEmptyCollection"));fixed()
        return pair("false","@Z(0)")
    }
    if(f==op("filter")){
        if(hash)params(a,2)
        else{if(a!="a:" (base+2))return fail("arity");fixed()}
        x=variable("p");m=dict(d+1)
        return pair(bin(present[m],"&&",testAt(x,"KEY",val[m])),val[m])
    }
    if(f==op("insert") || f==op("insertIfNew") || f==op("erase")){
        params(a,(map && f!=op("erase"))?3:2)
        m=dict(d+1);x=variable("k")
        p=bin("KEY","==",x)
        if(f==op("erase"))return pair(bin(neg(p),"&&",present[m]),val[m])
        y=map?variable("v"):"KEY"
        # Test absence once at the insertion key. A successful lookup at
        # another key must already have been present in the old dictionary.
        q=f==op("insertIfNew")?bin(p,"&&",neg(present[readAt(m,x)])):p
        return pair(bin(p,"||",present[m]),map?choose(q,y,val[m]):"KEY")
    }
    return fail("dictionary")
}
function member(a,f,    m,x){
    if(a!="a:5" || (f!="c:Membership.mem@[u%2C%20" height "]" &&
       (!map || f!="c:Membership.mem@[u%2C%20max%20v%20u]")))return fail("membership")
    ref(1);collection();memInst()
    m=dict(0);x=variable("k")
    return present[readAt(m,x)]
}
function getSignature(h){
    collection();ref(1);ref(2)
    if(t[pos++]!~/^l:/)return fail("lambda")
    collection()
    if(t[pos++]!~/^l:/)return fail("lambda")
    ref(1,1);need("a:5");need("c:Membership.mem@[u%2C%20" h "]")
    ref(1,2);collection(2);memInst(2);need("v:1");need("v:0")
}
function getInstance(f,partial,    h,suffix){
    if(!map)return fail("lookup")
    h=index(f,"max%20v%20u")?"max%20v%20u":height
    suffix="@[" h "%2C%20u%2C%20v]"
    if(f!=(partial?"c:GetElem.getElem":"c:GetElem?.getElem?") suffix)return fail("lookup")
    getSignature(h)
    if(partial){
        need("a:5");need("c:GetElem?.toGetElem" suffix);getSignature(h)
    }
    need("a:" full);need(op("instGetElem?Mem"));fixed();evidence()
}
function typed(i,opt){
    if(opt){need("a:1");need("c:Option@[" (i==1?"u":"v") "]")}
    ref(i)
}
function repeatRange(start,end,    i){
    for(i=start;i<end;i++)need(t[i])
}
function decision(start,end,    ty){
    if(t[start]!="a:3" || t[start+1]!="c:Eq@[1]")return fail("decision")
    ty=t[start+2]
    if(ty!="c:Bool" && ty!="c:Ordering")return fail("decision-type")
    need("a:2");need("c:instDecidableEq" substr(ty,3))
    repeatRange(start+3,end)
}
function condition(d,   start,end,x,mid,y){
    start=pos
    if(t[pos]=="a:2" && t[pos+1]=="c:And"){
        pos+=2;start=pos;x=prop(d+1);mid=pos
        need("a:1");need("c:Not")
        if(t[pos+1]!~/^c:Membership\.mem@/)return fail("decision")
        y=prop(d+1);end=pos
        need("a:4");need("c:instDecidableAnd");repeatRange(start,end)
        decision(start,mid)
        need("a:2");need("c:instDecidableNot");repeatRange(mid+2,end)
        need("a:" (full+2));need(op("instDecidableMem"));fixed();evidence()
        # The membership argument here is restricted to two local variables.
        if(end-(mid+2)!=3+(base+2)+(full+2)+2 ||
           t[end-2]!~/^v:/ || t[end-1]!~/^v:/)return fail("decision-member")
        need(t[end-2]);need(t[end-1])
        return bin(x,"&&",neg(y))
    }
    x=prop(d+1);end=pos
    decision(start,end)
    return x
}
function value(i,opt,d,   a,f,x,y,z,p,m,l,key,partial){
    if(bad || d>15)return fail("depth")
    if(!opt && t[pos]~/^v:/)return variable(i==1?"k":"v")
    a=t[pos++];f=t[pos++];l=i==1?"u":"v"
    if(a=="a:5" && f=="c:ite@[" l "+1]"){
        typed(i,opt);x=condition(d+1)
        y=value(i,opt,d+1);z=value(i,opt,d+1)
        if(!opt)return choose(x,y,z)
        return pair(choose(x,present[y],present[z]),choose(x,val[y],val[z]))
    }
    if(opt && a=="a:1" && f=="c:Option.none@[" l "]"){ref(i);return pair("false","@Z(0)")}
    if(opt && a=="a:2" && f=="c:Option.some@[" l "]"){ref(i);return pair("true",value(i,0,d+1))}
    if(!opt && a=="a:3" && f=="c:Option.getD@[" l "]"){
        ref(i);x=value(i,1,d+1);y=value(i,0,d+1)
        return choose(present[x],val[x],y)
    }
    if(opt && a=="a:3" && f=="c:Option.filter@[" l "]"){
        ref(i)
        if(map){
            if(i!=2 || t[pos++]!~/^l:/)return fail("predicate")
            ref(2);n++;need("a:2");p=variable("p");x=variable("k");need("v:0");n--
        }else p=variable("p")
        y=value(i,1,d+1)
        return pair(bin(present[y],"&&",testAt(p,map?x:val[y],val[y])),val[y])
    }
    if(opt && a=="a:7" && i==2 && f~/^c:GetElem\?\.getElem\?@/)getInstance(f,0)
    else if(!opt && a=="a:8" && i==2 && f~/^c:GetElem\.getElem@/){partial=1;getInstance(f,1)}
    else{
        key=map && i==1
        partial=!opt && f==op(key?"getKey":"get")
        if(!partial && f!=op((key?"getKey":"get") (opt?"?":"D")))return fail("value")
        params(a,opt?2:3)
    }
    m=dict(0);x=variable("k");y=readAt(m,x)
    if(i==1)y=pair(present[y],x)
    if(partial){
        z=slot()
        if(!z || z>n || !(z in proof) || proof[z]!=present[y])return fail("lookup-proof")
        return val[y]
    }
    if(opt)return y
    z=value(i,0,d+1)
    return choose(present[y],val[y],z)
}
function boolExpr(d,    a,f,x,y,m){
    if(bad || d>15)return fail("depth")
    a=t[pos++]
    if(a=="c:Bool.true")return "true"
    if(a=="c:Bool.false")return "false"
    f=t[pos++]
    if(f~/^v:/ && a==(map?"a:2":"a:1")){
        pos--;m=variable("p");x=value(1,0,d+1)
        if(map)y=value(2,0,d+1)
        return testAt(m,x,y)
    }
    if(a=="a:4" && f=="c:BEq.beq@[u]" && hash){
        ref(1);ref(cmp);x=variable("k");y=variable("k")
        return bin(x,"==",y)
    }
    if(a=="a:1" && f=="c:Bool.not")return neg(boolExpr(d+1))
    if(a=="a:2" && (f=="c:Bool.and" || f=="c:Bool.or")){
        x=boolExpr(d+1);y=boolExpr(d+1)
        return bin(x,f=="c:Bool.and"?"&&":"||",y)
    }
    if(f==op("contains")){
        params(a,2);m=dict(0);x=variable("k")
        return present[readAt(m,x)]
    }
    if(f==op("isEmpty")){
        params(a,1);m=dict(0)
        return "(forall (@Z key) { " neg(present[readAt(m,"key")]) " })"
    }
    if(a=="a:2" && f~/^c:Option\.(isSome|isNone)@\[[uv]\]$/){
        x=f~/@\[u\]$/?1:2
        if(!map && x==2)return fail("option")
        ref(x);y=value(x,1,d+1)
        return f~/isSome/?present[y]:neg(present[y])
    }
    return fail("boolean")
}
function prop(d,   a,f,x,y,z,opposite,i,opt,start,end){
    if(bad || d>16)return fail("depth")
    a=t[pos++];f=t[pos++]
    if(a=="a:2" && f=="c:Exists@[0]" && t[pos+1]~/^c:Membership\.mem@/){
        start=pos;x=prop(d+1);end=pos
        if(t[pos++]!~/^l:/)return fail("proof-lambda")
        repeatRange(start,end)
        proof[++n]=x;y=prop(d+1);delete proof[n--]
        return bin(x,"&&",y)
    }
    if(a=="a:1" && f=="c:Not")return neg(prop(d+1))
    if(a=="a:2" && f~/^c:(And|Or|Iff)$/){
        x=prop(d+1);y=prop(d+1)
        return f=="c:Iff"?iff(x,y):bin(x,f=="c:And"?"&&":"||",y)
    }
    if(f~/^c:Membership\.mem@/)return member(a,f)
    if(a!="a:3" || f!~/^c:(Eq|Ne)@/)return fail("proposition")
    opposite=f~/^c:Ne@/
    if(f~/@\[1\]$/ && t[pos]=="c:Bool"){
        pos++;x=boolExpr(d+1);y=boolExpr(d+1);z=iff(x,y)
    }else if(!hash && f~/@\[1\]$/ && t[pos]=="c:Ordering"){
        pos++;need("a:2");ref(cmp)
        x=variable("k");y=variable("k");need("c:Ordering.eq")
        z=bin(x,"==",y)
    }else if(f~/@\[[uv]\+1\]$/){
        i=f~/@\[u\+1\]$/?1:2
        if(i==2 && !map)return fail("carrier")
        opt=t[pos]=="a:1";typed(i,opt)
        x=value(i,opt,d+1);y=value(i,opt,d+1)
        z=opt?same(x,y):bin(x,"==",y)
    }else return fail("equality")
    return opposite?neg(z):z
}
function decode(    x,i,hyp,goal,j){
    if(length($5)>16000)return fail("size")
    delete t;delete role;delete present;delete val;delete proof
    last=split($5,t," ");pos=1;n=count=law=hashLaw=0;args=""
    binder();need("u:u+1")
    if(map){binder();need("u:v+1")}
    binder();cmp=n
    if(hash){
        need("a:1");need("c:BEq@[u]");ref(1,-1)
        binder();need("a:1");need("c:Hashable@[u+1]");ref(1,-1)
    }else{
        if(t[pos++]!~/^p:/)return fail("comparator")
        ref(1,-1)
        if(t[pos++]!~/^p:/)return fail("comparator")
        ref(1);need("c:Ordering")
    }
    while(!bad && t[pos]~/^[phsj]:/){
        j=t[pos++]~/^j:/
        if(j && hash && t[pos+1]=="c:EquivBEq@[u]" && !law){
            need("a:2");pos++;ref(1);ref(cmp);law=++n
        }else if(j && hash && t[pos+1]=="c:LawfulHashable@[u]" && !hashLaw){
            need("a:3");pos++;ref(1);ref(cmp);ref(cmp+1);hashLaw=++n
        }else if(j && !hash && t[pos+1]=="c:Std.TransCmp@[u]" && !law){
            need("a:2");pos++;ref(1);ref(cmp);law=++n
        }else if(j)return fail("instance")
        else if(t[pos]~/^v:/){
            i=slot()
            if(i!=1 && !(map && i==2))return fail("parameter")
            n++;add(i==1?"k":"v","@Z")
        }else if(t[pos]~/^p:/ && t[pos+1]~/^v:/){
            pos++;ref(1)
            if(map){
                if(t[pos++]!~/^p:/)return fail("predicate")
                ref(2,1)
            }
            need("c:Bool");n++;add("p",map?"@Map<@Z,@Set<@Z>>":"@Set<@Z>")
        }else if(t[pos+1]==ns level){
            collection();n++;add("m",map?"@Map<@Z,@Z>":"@Set<@Z>")
        }else{
            x=prop(0);proof[++n]=x;hyp=hyp?bin(hyp,"&&",x):x
        }
    }
    if(bad)return ""
    goal=prop(0)
    if(pos!=last+1)return fail("trailing")
    if(!args || goal=="true" || goal=="false" || goal==hyp)return fail("constant")
    return "law math_" name "(" args ")" (hyp?" expects (" hyp ")":"") " proves (" goal ");"
}
{
    if($1!="D1" || NF!=7 || $2!="lean" || directID!~/^Option\.std_/)exit 2
    split($3,path,".");ns="c:Std." path[2]
    hash=ns~/Hash/;ext=ns~/Ext/;map=ns~/Map$/
    base=2+map+hash;full=base+ext*(1+hash)
    level=map?"@[u%2C%20v]":"@[u]"
    height=map?"max%20u%20v":"u"
    name=directID;sub(/\./,"_",name);bad=""
    line=decode()
    if(length(line)>2000)bad="size"
    if(bad)print $3 "\tdecode\t" bad > (dir "/rejected.tsv")
    else{
        print directID "\t" $3 > (dir "/origins.tsv")
        print "lean\t" directID "\t" line > (dir "/candidates.tsv")
    }
}
