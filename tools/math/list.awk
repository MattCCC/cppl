# List at mathematical integer elements. A term has a length and an
# index function. The index function is used only below both lengths.
BEGIN { FS="\t" }
function fail(r){ if (!bad) bad=r;return "" }
function need(x){ if(t[pos++]!=x) fail("type-or-instance") }
function carrier(){ need("v:" (bound-1)) }
function listtype(){need("a:1");need("c:List" lo);carrier()}
function value(kind,  x,k){
    x=t[pos++];k=bound-substr(x,3)
    if(x!~/^v:[0-9]+$/ || k<2 || k>bound || role[k]!=kind)return fail("variable")
    return kind k
}
function bin(a,s,b){
    if(length(a)+length(b)>820)return fail("size")
    return "(" a " " s " " b ")"
}
function cond(a,b,c){
    if(length(a)+length(b)+length(c)>820)return fail("size")
    return "(" a " ? " b " : " c ")"
}
function plus(a,b){return a=="@N(0)"?b:(b=="@N(0)"?a:bin(a,"+",b))}
function minus(a,b){return cond(bin(a,"<",b),"@N(0)",bin(a,"-",b))}
function nat(d,    a,b,f,k,n){
    if(d>22 || bad)return fail("depth")
    if(t[pos]~/^v:/)return value("n")
    k=t[pos++];f=t[pos++]
    if(k=="a:2" && f=="c:List.length" lo){
        carrier(); a=seq(d+1)
        return len[a]
    }
    if(k=="a:3" && f=="c:OfNat.ofNat@[0]"){
        need("c:Nat");n=t[pos++];need("a:1");need("c:instOfNatNat");need(n)
        if(n!~/^n:[012]$/)return fail("literal")
        return "@N(" substr(n,3) ")"
    }
    if(k=="a:1" && f=="c:Nat.succ")return plus(nat(d+1),"@N(1)")
    if(k=="a:6" && (f=="c:HAdd.hAdd@[0%2C%200%2C%200]" || f=="c:HSub.hSub@[0%2C%200%2C%200]")){
        need("c:Nat");need("c:Nat");need("c:Nat");need("a:2")
        n=substr(f,4,3)
        need("c:instH" n "@[0]");need("c:Nat");need("c:inst" n "Nat")
        a=nat(d+1);b=nat(d+1)
        return n=="Add"?plus(a,b):minus(a,b)
    }
    return fail("natural-operation")
}
function make(l,indexer,  key){
    if(length(l)+length(indexer)>850)return fail("size")
    key=++num;len[key]=l;body[key]=indexer
    return key
}
function get(a,i,   code){
    code=body[a]
    gsub(/INDEX/,i,code)
    if(length(code)>850)return fail("size")
    return code
}
function append(a,b,   i){
    if(len[a]=="@N(0)")return b
    if(len[b]=="@N(0)")return a
    i=bin("INDEX","-",len[a])
    return make(plus(len[a],len[b]),cond(bin("INDEX","<",len[a]),body[a],get(b,i)))
}
function seq(d,   k,f,a,b,v,l,i){
    if(d>22 || bad)return fail("depth")
    if(t[pos]~/^v:/){
        v=value("s")
        return make("size(" v ")","at(" v ", INDEX)")
    }
    k=t[pos++];f=t[pos++]
    if(k=="a:6" && f=="c:HAppend.hAppend@[" u "%2C%20" u "%2C%20" u "]"){
        listtype();listtype();listtype()
        need("a:2");need("c:instHAppendOfAppend" lo);listtype()
        need("a:1");need("c:List.instAppend" lo);carrier()
        a=seq(d+1);b=seq(d+1)
        return append(a,b)
    }
    carrier()
    if(k=="a:1" && f=="c:List.nil" lo)return make("@N(0)","@Z(0)")
    if(k=="a:3" && f=="c:List.cons" lo){
        v=value("e");b=seq(d+1)
        return append(make("@N(1)",v),b)
    }
    if(k=="a:2" && f=="c:List.reverse" lo){
        a=seq(d+1)
        return make(len[a],get(a,bin(bin(len[a],"-","1"),"-","INDEX")))
    }
    if(k=="a:3" && f=="c:List.replicate" lo){
        l=nat(d+1);v=value("e")
        return make(l,v)
    }
    if(k=="a:3" && (f=="c:List.take" lo || f=="c:List.drop" lo)){
        i=nat(d+1);a=seq(d+1)
        if(f=="c:List.take" lo)return make(cond(bin(i,"<",len[a]),i,len[a]),body[a])
        return make(minus(len[a],i),get(a,plus(i,"INDEX")))
    }
    return fail("sequence-operation")
}
function prop(d,top,  k,f,a,b,c,x,y,idx,sign){
    if(d>20 || bad)return fail("depth")
    k=t[pos++];f=t[pos++]
    if(k=="a:1" && f=="c:Not")return "(!" prop(d+1,0) ")"
    if(k=="a:2" && (f=="c:And" || f=="c:Or" || f=="c:Iff")){
        a=prop(d+1,0);b=prop(d+1,0)
        if(f=="c:Iff")return bin(bin(a,"->",b),"&&",bin(b,"->",a))
        return bin(a,(f=="c:And"?"&&":"||"),b)
    }
    if(k=="a:4" && (f=="c:LT.lt@[0]" || f=="c:LE.le@[0]")){
        need("c:Nat");need(f=="c:LT.lt@[0]"?"c:instLTNat":"c:instLENat")
        a=nat(d+1);b=nat(d+1)
        return bin(a,(f=="c:LT.lt@[0]"?"<":"<="),b)
    }
    if(k!="a:3")return fail("proposition")
    if(f=="c:Eq@[1]" && t[pos]=="c:Nat"){
        pos++;a=nat(d+1);b=nat(d+1)
        if(a==b)return fail("reflexive")
        return bin(a,"==",b)
    }
    if(f!="c:Eq" hi)return fail("equality")
    if(t[pos]~/^v:/){carrier();a=value("e");b=value("e");return bin(a,"==",b)}
    listtype();a=seq(d+1);b=seq(d+1)
    if(len[a]==len[b] && body[a]==body[b])return fail("reflexive")
    c=bin(len[a],"==",len[b])
    if(len[a]=="@N(0)" || len[b]=="@N(0)" || body[a]==body[b])return c
    idx=top?"item":"j"
    x=bin(idx,"<",len[a])
    if(len[a]!=len[b])x=bin(x,"&&",bin(idx,"<",len[b]))
    y=bin(x,"->",bin(get(a,idx),"==",get(b,idx)))
    if(top)args=args ", @N item"
    else y="(forall (@N j) { " y " })"
    return len[a]==len[b]?y:bin(c,"&&",y)
}
function decode(  hyp,k,a,goal){
    total=split($5,t," ")
    if(t[1]!~/^[phs]:/ || t[2]!~/^u:[a-zA-Z0-9_]+\+1$/)return fail("domain")
    u=substr(t[2],3,length(t[2])-4)
    lo="@[" u "]";hi="@[" u "+1]"
    pos=3;bound=1;num=0;args=""
    while(!bad && t[pos]~/^[phs]:/){
        pos++
        if(!hyp && t[pos]=="c:Nat"){pos++;k="n"}
        else if(!hyp && t[pos]=="v:" (bound-1)){carrier();k="e"}
        else if(!hyp && t[pos]=="a:1" && t[pos+1]=="c:List" lo){listtype();k="s"}
        else{
            a=prop(0,0)
            hyp=hyp?bin(hyp,"&&",a):a
            role[++bound]="P";continue
        }
        role[++bound]=k
        args=args (args?", ":"") (k=="e"?"@Z ":(k=="n"?"@N ":"@Seq<@Z> ")) k bound
    }
    if(!args)return fail("binder")
    goal=prop(0,1)
    if(pos!=total+1)return fail("trailing")
    return "law math_List_" id "(" args ")" (hyp?" expects (" hyp ")":"") " proves (" goal ");"
}
{
    if($2!="lean" || $3!~/^List\.[A-Za-z0-9_]+$/ || NF!=7 || $1!="D1") exit 2
    id=substr($3,6);bad=""
    line=decode()
    if(length(line)>2000)bad="size"
    if(bad)print $3,bad > rejected
    else print $3 "\t" line
}
