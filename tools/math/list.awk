# List at mathematical integer or natural elements. A term has a length and an
# index function. Use the latter only below the corresponding length.
BEGIN { FS="\t" }
function fail(r,expected){
    if(!bad){
        bad=r
        if(trace!="")print $3,r,pos-1,(pos>1 && pos<=total+1?t[pos-1]:"-"),(expected!=""?expected:"-") > trace
    }
    return ""
}
function need(x){ if(t[pos++]!=x) fail("type-or-instance",x) }
function typeAt(x,depth,   k){
    if(natList)return 0
    if(x!~/^v:(0|[1-9][0-9]*)$/)return 0
    k=bound+depth-substr(x,3)
    return k>=1 && k<=bound && role[k]=="T"?k:0
}
function useType(k){
    domain=k;u=natList?"0":universe[k];lo="@[" u "]";hi=natList?"@[1]":"@[" u "+1]"
}
function carrier(){ need(natList?"c:Nat":"v:" (bound-domain)) }
function listtype(){need("a:1");need("c:List" lo);carrier()}
function reference(kind,x,   k){
    k=bound-substr(x,3)
    if(x!~/^v:(0|[1-9][0-9]*)$/ || k<1 || k>bound || role[k]!=kind)return fail("variable")
    if(kind~/^[esqmrBDL]$/ && resultType[k]!=domain)return fail("variable-type")
    return kind k
}
function value(kind){return reference(kind,t[pos++])}
# Boolean equality may be identified with propositional equality only
# for the very instance covered by LawfulBEq or derived from DecidableEq.
function equalityInstance(){
    if(t[pos]~/^v:/){
        if(!lawful || value("B")!=beq)return fail("equality-instance")
    }else{
        need("a:2");need("c:instBEqOfDecidableEq" lo);carrier()
        if(natList && t[pos]=="c:instDecidableEqNat"){pos++;return}
        if(value("D")!=decision)return fail("equality-instance")
    }
}
function instanceBinder(   k,f){
    k=t[pos++];f=t[pos++]
    if(k=="a:1" && f=="c:DecidableEq" hi && !decision){
        carrier();role[++bound]="D";decision="D" bound
    }else if(k=="a:1" && f=="c:BEq" lo && !beq){
        carrier();role[++bound]="B";beq="B" bound
    }else if(k=="a:2" && f=="c:LawfulBEq" lo && beq && !lawful){
        carrier()
        if(value("B")!=beq)return fail("equality-instance")
        role[++bound]="L";lawful="L" bound
    }else return fail("instance")
    resultType[bound]=domain
}
function bin(a,s,b){
    if(length(a)+length(b)>820)return fail("size")
    # Keep an implication to a call distinct from C++ member access.
    if(s=="->" && b~/^contains\(/)b="(" b ")"
    return "(" a " " s " " b ")"
}
function cond(a,b,c){
    if(length(a)+length(b)+length(c)>820)return fail("size")
    return "(" a " ? " b " : " c ")"
}
function plus(a,b){return a=="@N(0)"?b:(b=="@N(0)"?a:bin(a,"+",b))}
function minus(a,b){return cond(bin(a,"<",b),"@N(0)",bin(a,"-",b))}
function remainder(a,b){
    if(b=="@N(0)")return a
    return cond(bin(b,"==","@N(0)"),a,bin(a,"%",b))
}
# A finite search has a unique result. Keep its characterization inside
# the proposition using it, including under negation and in premises.
function localValue(type,definition,    i,name){
    for(i=1;i<=locals;i++)if(defs[i]==definition && sorts[i]==type)return "aux" i
    if(locals>=8 || length(definition)>820)return fail("size")
    name="aux" ++locals
    defs[locals]=definition;sorts[locals]=type
    return name
}
function testAt(a,v,i,operation,   x){
    x=get(a,i)
    if(operation=="predicate")return "contains(" v ", " x ")"
    if(operation=="until")return "(!contains(" v ", " x "))"
    return bin(x,"==",v)
}
function firstIndex(a,v,operation,    range,earlier,found){
    range=bin("RESULT","<=",len[a])
    earlier=operation?"(!" testAt(a,v,"j",operation) ")":bin(get(a,"j"),"!=",v)
    earlier=bin(bin("j","<","RESULT"),"->",earlier)
    found=bin(bin("RESULT","<",len[a]),"->",testAt(a,v,"RESULT",operation))
    return localValue("@N",bin(range,"&&",bin(found,"&&","(forall (@N j) { " earlier " })")))
}
function prefixCounts(a,v,operation,   sizes,initial,step){
    sizes=bin("size(RESULT)","==",plus(len[a],"@N(1)"))
    initial=bin("at(RESULT, @N(0))","==","@N(0)")
    step=cond(testAt(a,v,"j",operation),"@N(1)","@N(0)")
    step=bin("at(RESULT, (j + @N(1)))","==",plus("at(RESULT, j)",step))
    step=bin(bin("j","<",len[a]),"->",step)
    return localValue("@Seq<@N>",bin(sizes,"&&",bin(initial,"&&","(forall (@N j) { " step " })")))
}
# The rank of a retained element is the number of earlier matches.
# The rank increases by exactly one on each match, so all result
# positions are determined, including the empty result.
function filtered(a,p,   ranks,size,point,result){
    ranks=prefixCounts(a,p,"predicate")
    size=bin("size(RESULT)","==","at(" ranks ", " len[a] ")")
    point=bin("at(RESULT, at(" ranks ", j))","==",get(a,"j"))
    point=bin(bin(bin("j","<",len[a]),"&&",testAt(a,p,"j","predicate")),"->",point)
    result=localValue("@Seq<@Z>",bin(size,"&&","(forall (@N j) { " point " })"))
    return make("size(" result ")","at(" result ", INDEX)")
}
function nat(d,    a,b,f,k,n,outer,ty,start,end,i){
    if(d>22 || bad)return fail("depth")
    if(t[pos]~/^v:/)return value("n")
    k=t[pos++];f=t[pos++]
    if(natList && (f~/^c:List\.(head|getLast|headD|getLastD|getD)@/ || f~/^c:GetElem\.getElem@/)){
        pos-=2
        return element(d+1,1)
    }
    if(k=="a:5" && f=="c:ite@[1]" && t[pos]=="c:Nat" && t[pos+2]=="c:LT.lt@[0]"){
        pos++;need("a:4");need("c:LT.lt@[0]");need("c:Nat");need("c:instLTNat")
        start=pos;a=nat(d+1);b=nat(d+1);end=pos
        need("a:2");need("c:Nat.decLt")
        for(i=start;i<end;i++)need(t[i])
        if(bad)return ""
        n=nat(d+1)
        return cond(bin(a,"<",b),n,nat(d+1))
    }
    ty=typeAt(t[pos])
    if(k=="a:2" && ((ty && f=="c:List.length@[" universe[ty] "]") ||
                     (natList && f=="c:List.length@[0]"))){
        outer=domain;useType(natList?1:ty)
        carrier(); a=seq(d+1)
        useType(outer)
        return len[a]
    }
    if(k=="a:3" && f=="c:OfNat.ofNat@[0]"){
        need("c:Nat");n=t[pos++];need("a:1");need("c:instOfNatNat");need(n)
        if(n!~/^n:[012]$/)return fail("literal")
        return "@N(" substr(n,3) ")"
    }
    if(k=="a:1" && f=="c:Nat.succ")return plus(nat(d+1),"@N(1)")
    if(k=="a:4" && (f=="c:List.idxOf" lo || f=="c:List.count" lo)){
        carrier();equalityInstance()
        b=element(d+1);a=seq(d+1)
        if(f=="c:List.idxOf" lo)return firstIndex(a,b)
        return "at(" prefixCounts(a,b) ", " len[a] ")"
    }
    if(k=="a:3" && (f=="c:List.findIdx" lo || f=="c:List.countP" lo)){
        carrier();b=value("q");a=seq(d+1)
        if(f=="c:List.findIdx" lo)return firstIndex(a,b,"predicate")
        return "at(" prefixCounts(a,b,"predicate") ", " len[a] ")"
    }
    if(k=="a:4" && f=="c:Min.min@[0]"){
        need("c:Nat");need("c:instMinNat")
        a=nat(d+1);b=nat(d+1)
        return cond(bin(a,"<",b),a,b)
    }
    if(k=="a:6" && f=="c:HMod.hMod@[0%2C%200%2C%200]"){
        need("c:Nat");need("c:Nat");need("c:Nat");need("a:2")
        need("c:instHMod@[0]");need("c:Nat");need("c:Nat.instMod")
        a=nat(d+1);b=nat(d+1)
        return remainder(a,b)
    }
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
function rotate(a,i){
    if(len[a]=="@N(0)")return a
    return make(len[a],get(a,remainder(plus("INDEX",i),len[a])))
}
function reversed(a){
    return make(len[a],get(a,bin(bin(len[a],"-","1"),"-","INDEX")))
}
function getInstance(optional){
    listtype();need("c:Nat");carrier()
    # fun (xs : List α) (i : Nat) => i < xs.length
    if(t[pos++]!~/^l:/)fail("type-or-instance")
    listtype()
    if(t[pos++]!~/^l:/)fail("type-or-instance")
    need("c:Nat");need("a:4");need("c:LT.lt@[0]");need("c:Nat");need("c:instLTNat")
    need("v:0");need("a:2");need("c:List.length" lo)
    need(natList?"c:Nat":"v:" (bound+2-domain));need("v:1")
    need("a:1");need("c:List.instGetElem" (optional?"?":"") "NatLtLength" lo);carrier()
}
# Option values are a presence condition and an expression defined only
# under that condition. Keep all reads inside their corresponding guards.
function optionPair(p,v){
    present[++options]=p;payload[options]=v
    return options
}
# The decision has to repeat the actual operands, even when two
# different list expressions have the same size.
function optionTest(d,    k,f,op,dec,start,end,i,a,b){
    k=t[pos++];f=t[pos++];need("c:Nat")
    if(k=="a:3" && f=="c:Eq@[1]"){op="==";dec="c:instDecidableEqNat"}
    else if(k=="a:4" && f=="c:LT.lt@[0]"){
        need("c:instLTNat");op="<";dec="c:Nat.decLt"
    }else if(k=="a:4" && f=="c:LE.le@[0]"){
        need("c:instLENat");op="<=";dec="c:Nat.decLe"
    }else return fail("option-test")
    start=pos;a=nat(d+1);b=nat(d+1);end=pos
    need("a:2");need(dec)
    for(i=start;i<end && !bad;i++)
        need(t[i])
    if(arrayView)for(i=0;i<end-start && !bad;i++)
        if(originalToken[start+i]!=originalToken[end+2+i])return fail("option-test")
    return bin(a,op,b)
}
function optionalValue(d,    k,f,a,b,i,v,outer,ty){
    if(bad || d>18)return fail("depth")
    k=t[pos++];f=t[pos++]
    if(k=="a:1" && f=="c:Option.none" lo){
        carrier();return optionPair("false",natList?"@N(0)":"@Z(0)")
    }
    if(k=="a:2" && f=="c:Option.some" lo){
        carrier();return optionPair("true",element(d+1))
    }
    if(k=="a:2" && (f=="c:List.head?" lo || f=="c:List.getLast?" lo)){
        carrier();a=seq(d+1)
        i=f=="c:List.head?" lo?"@N(0)":bin(len[a],"-","@N(1)")
        return optionPair(bin("@N(0)","<",len[a]),get(a,i))
    }
    if(k=="a:7" && f=="c:GetElem?.getElem?@[" u "%2C%200%2C%20" u "]"){
        getInstance(1);a=seq(d+1);i=nat(d+1)
        return optionPair(bin(i,"<",len[a]),get(a,i))
    }
    if(k=="a:3" && f=="c:List.find?" lo){
        carrier();v=value("q");a=seq(d+1);i=firstIndex(a,v,"predicate")
        return optionPair(bin(i,"<",len[a]),get(a,i))
    }
    if(k=="a:3" && f=="c:Option.or" lo){
        carrier();a=optionalValue(d+1);b=optionalValue(d+1)
        return optionPair(bin(present[a],"||",present[b]),cond(present[a],payload[a],payload[b]))
    }
    if(k=="a:5" && f=="c:ite" hi){
        need("a:1");need("c:Option" lo);carrier()
        v=optionTest(d+1);a=optionalValue(d+1);b=optionalValue(d+1)
        return optionPair(cond(v,present[a],present[b]),cond(v,payload[a],payload[b]))
    }
    if(k=="a:4" && f~/^c:Option\.map@/){
        ty=typeAt(t[pos])
        if(!ty || f!="c:Option.map@[" universe[ty] "%2C%20" u "]")return fail("map-type")
        pos++;carrier();v=value("m")
        if(bad || inputType[substr(v,2)]!=ty)return fail("map-type")
        outer=domain;useType(ty);a=optionalValue(d+1);useType(outer)
        return optionPair(present[a],applyMap(v,payload[a]))
    }
    return fail("option-operation")
}
function sameOption(a,b,    p,q,equal){
    p=present[a];q=present[b]
    if(p==q && payload[a]==payload[b])return fail("reflexive")
    if(p=="false")return "(!" q ")"
    if(q=="false")return "(!" p ")"
    equal=bin(payload[a],"==",payload[b])
    if(p=="true")return bin(q,"&&",equal)
    if(q=="true")return bin(p,"&&",equal)
    return bin(bin(p,"==",q),"&&",bin("(!" p ")","||",equal))
}
# Function parameters can only be applied at finitely many input values.
# A map containing these pairs realizes the same observations. Conversely
# every map extends to a total function by using zero at missing keys.
function applyMap(m,x){
    return cond("contains(" m ", " x ")","at(" m ", " x ")","@Z(0)")
}
# Identify the actual list and index, not just their computed length or
# value. Absolute binder levels stay stable when a premise is introduced.
# Terms with local binders need a separate scope walk and are not keys.
function operandKey(start,end,    i,x,key){
    for(i=start;i<end;i++){
        x=arrayView?originalToken[i]:t[i]
        if(x~/^[phsjl]:/)return ""
        if(x~/^v:/)x="level:" (bound-substr(x,3))
        key=key " " x
    }
    return key
}
function element(d,lookup,   k,f,a,i,v,outer,start,key,indexKey){
    if(natList && !lookup)return nat(d+1)
    if(t[pos]~/^v:/)return value("e")
    if(d>22 || bad)return fail("depth")
    k=t[pos++];f=t[pos++]
    if(k=="a:1" && f~/^v:/){
        v=reference("m",f)
        if(bad)return ""
        outer=domain;useType(inputType[substr(v,2)])
        a=element(d+1)
        useType(outer)
        return applyMap(v,a)
    }
    if(k=="a:8" && f=="c:GetElem.getElem@[" u "%2C%200%2C%20" u "]"){
        getInstance()
        start=pos;a=seq(d+1);key=operandKey(start,pos)
        start=pos;i=nat(d+1);indexKey=operandKey(start,pos)
        if(!key || !indexKey || proof[value("P")]!=key "|" indexKey)return fail("bound-proof")
        return get(a,i)
    }
    if(k=="a:3" && (f=="c:List.head" lo || f=="c:List.getLast" lo)){
        carrier();start=pos;a=seq(d+1);key=operandKey(start,pos)
        if(!key || proof[value("P")]!=key)return fail("nonempty-proof")
        i=f=="c:List.head" lo?"@N(0)":bin(len[a],"-","@N(1)")
        return get(a,i)
    }
    if((k=="a:4" && f=="c:List.getD" lo) ||
       (k=="a:3" && (f=="c:List.headD" lo || f=="c:List.getLastD" lo))){
        carrier();a=seq(d+1)
        i=k=="a:4"?nat(d+1):"@N(0)"
        v=element(d+1)
        return cond(bin(i,"<",len[a]),get(a,f=="c:List.getLastD" lo?bin(len[a],"-","@N(1)"):i),v)
    }
    return fail("element-operation")
}
# Require default start and stop on the very same array. The list
# projection for a full traversal need not hold on a subrange.
function fullRange(first,last,    key,start){
    key=operandKey(first,last)
    need("a:3");need("c:OfNat.ofNat@[0]");need("c:Nat");need("n:0")
    need("a:1");need("c:instOfNatNat");need("n:0")
    need("a:2");need("c:List.length" lo);carrier()
    start=pos
    if(!key)return fail("range")
    pos+=last-first
    if(pos>total+1 || operandKey(start,pos)!=key)return fail("range")
}
function seq(d,   k,f,a,b,v,l,i,outer,ty,start,key,indexKey,j,jKey){
    if(d>22 || bad)return fail("depth")
    if(t[pos]~/^v:/){
        v=value("s")
        return make("size(" v ")","at(" v ", INDEX)")
    }
    k=t[pos++];f=t[pos++]
    if(natList && k=="a:1" && f=="c:List.range")return make(nat(d+1),"INDEX")
    if(natList && k=="a:3" && f=="c:List.range'"){
        a=nat(d+1);l=nat(d+1);b=nat(d+1)
        return make(l,plus(a,b=="@N(1)"?"INDEX":bin(b,"*","INDEX")))
    }
    if(natList && k=="a:4" && f=="c:List.map@[0%2C%200]"){
        carrier();carrier();need("c:Nat.succ")
        a=seq(d+1)
        return make(len[a],plus(body[a],"@N(1)"))
    }
    if(k=="a:4" && f~/^c:List\.map@/){
        ty=typeAt(t[pos])
        if(!ty || f!="c:List.map@[" universe[ty] "%2C%20" u "]")return fail("map-type")
        pos++;carrier();v=value("m")
        if(bad || inputType[substr(v,2)]!=ty)return fail("map-type")
        outer=domain;useType(ty)
        a=seq(d+1)
        useType(outer)
        return make(len[a],applyMap(v,body[a]))
    }
    if(k=="a:6" && f=="c:HAppend.hAppend@[" u "%2C%20" u "%2C%20" u "]"){
        listtype();listtype();listtype()
        if(arrayView && t[pos]=="a:1" && t[pos+1]=="c:Array.instHAppendList" lo){
            pos+=2;carrier()
        }else{
            need("a:2");need("c:instHAppendOfAppend" lo);listtype()
            need("a:1");need("c:List.instAppend" lo);carrier()
        }
        a=seq(d+1);b=seq(d+1)
        return append(a,b)
    }
    carrier()
    if(bad)return ""
    if(arrayView && k=="a:2"){
        if(f=="c:Array.toList" lo || f=="c:List.toArray" lo || f=="c:Array.mk" lo)
            return seq(d+1)
        if(f=="c:Array.emptyWithCapacity" lo){
            i=nat(d+1)
            return make("@N(0)",natList?"@N(0)":"@Z(0)")
        }
    }
    if(k=="a:4" && (f=="c:List.extract" lo || (arrayView && f=="c:Array.extract" lo))){
        a=seq(d+1);i=nat(d+1);j=nat(d+1)
        l=cond(bin(j,"<",len[a]),j,len[a])
        return make(minus(l,i),get(a,plus(i,"INDEX")))
    }
    if(arrayView && k=="a:5" && f=="c:Array.filter" lo){
        v=value("q");start=pos;a=seq(d+1)
        fullRange(start,pos)
        return filtered(a,v)
    }
    if(arrayView && ((k=="a:5" && (f=="c:Array.set" lo || f=="c:Array.insertIdx" lo)) ||
       (k=="a:6" && f=="c:Array.swap" lo) || (k=="a:4" && f=="c:Array.eraseIdx" lo))){
        start=pos;a=seq(d+1);key=operandKey(start,pos)
        start=pos;i=nat(d+1);indexKey=operandKey(start,pos)
        if(k=="a:5")v=element(d+1)
        if(f=="c:Array.insertIdx" lo){
            if(!key || !indexKey || proof[value("P")]!="le:" key "|" indexKey)return fail("bound-proof")
            b=cond(bin("INDEX","==",i),v,get(a,bin("INDEX","-","@N(1)")))
            return make(plus(len[a],"@N(1)"),cond(bin("INDEX","<",i),body[a],b))
        }
        if(k=="a:6"){start=pos;j=nat(d+1);jKey=operandKey(start,pos)}
        if(!key || !indexKey || proof[value("P")]!=key "|" indexKey)return fail("bound-proof")
        if(k=="a:5")return make(len[a],cond(bin("INDEX","==",i),v,body[a]))
        if(k=="a:4")return make(minus(len[a],"@N(1)"),cond(bin("INDEX","<",i),body[a],get(a,plus("INDEX","@N(1)"))))
        if(!jKey || proof[value("P")]!=key "|" jKey)return fail("bound-proof")
        return make(len[a],cond(bin("INDEX","==",i),get(a,j),cond(bin("INDEX","==",j),get(a,i),body[a])))
    }
    if(k=="a:1" && f=="c:List.nil" lo)return make("@N(0)",natList?"@N(0)":"@Z(0)")
    if(k=="a:3" && f=="c:List.cons" lo){
        v=element(d+1);b=seq(d+1)
        return append(make("@N(1)",v),b)
    }
    if(k=="a:3" && f=="c:List.concat" lo){
        a=seq(d+1);v=element(d+1)
        return make(plus(len[a],"@N(1)"),cond(bin("INDEX","==",len[a]),v,body[a]))
    }
    if(k=="a:3" && f=="c:List.rotate" lo){
        a=seq(d+1);i=nat(d+1)
        return rotate(a,i)
    }
    # modifyTailIdx followed by modifyHead changes exactly one existing
    # index. At or beyond the end there is no function application.
    if((k=="a:4" && f=="c:List.modify" lo) || (k=="a:3" && f=="c:List.modifyHead" lo)){
        if(k=="a:4"){
            a=seq(d+1);i=nat(d+1);v=value("m")
        }else{
            v=value("m");a=seq(d+1);i="@N(0)"
        }
        if(bad || inputType[substr(v,2)]!=domain)return fail("map-type")
        return make(len[a],cond(bin("INDEX","==",i),applyMap(v,body[a]),body[a]))
    }
    if(k=="a:3" && f=="c:List.tailD" lo){
        a=seq(d+1);b=seq(d+1)
        i=bin(len[a],"==","@N(0)")
        l=cond(i,len[b],bin(len[a],"-","@N(1)"))
        return make(l,cond(i,body[b],get(a,plus("@N(1)","INDEX"))))
    }
    if((k=="a:2" && f=="c:List.reverse" lo) || (k=="a:3" && f=="c:List.reverseAux" lo)){
        a=seq(d+1)
        b=reversed(a)
        return k=="a:2"?b:append(b,seq(d+1))
    }
    if(k=="a:3" && f=="c:List.replicate" lo){
        l=nat(d+1);v=element(d+1)
        return make(l,v)
    }
    if(k=="a:2" && (f=="c:List.tail" lo || f=="c:List.dropLast" lo)){
        a=seq(d+1)
        return make(minus(len[a],"@N(1)"),f=="c:List.tail" lo?get(a,plus("@N(1)","INDEX")):body[a])
    }
    # INDEX is below the result length. Off the end, set and eraseIdx
    # leave the list alone. insertIdx also accepts the end itself.
    if((k=="a:3" && (f=="c:List.eraseIdx" lo || f=="c:List.eraseP" lo)) ||
       (k=="a:4" && f=="c:List.erase" lo)){
        if(f=="c:List.eraseP" lo){
            v=value("q");a=seq(d+1);i=firstIndex(a,v,"predicate")
        }else{
            if(k=="a:4")equalityInstance()
            a=seq(d+1)
            i=k=="a:4"?firstIndex(a,element(d+1)):nat(d+1)
        }
        l=cond(bin(i,"<",len[a]),bin(len[a],"-","@N(1)"),len[a])
        return make(l,get(a,cond(bin("INDEX","<",i),"INDEX",plus("INDEX","@N(1)"))))
    }
    if(k=="a:3" && f=="c:List.filter" lo){
        v=value("q");a=seq(d+1)
        return filtered(a,v)
    }
    if(k=="a:3" && (f=="c:List.takeWhile" lo || f=="c:List.dropWhile" lo ||
                    f=="c:List.rtakeWhile" lo || f=="c:List.rdropWhile" lo)){
        v=value("q");a=seq(d+1)
        l=f=="c:List.rtakeWhile" lo || f=="c:List.rdropWhile" lo
        if(l)a=reversed(a)
        i=firstIndex(a,v,"until")
        if(f=="c:List.takeWhile" lo || f=="c:List.rtakeWhile" lo)b=make(i,body[a])
        else b=make(minus(len[a],i),get(a,plus(i,"INDEX")))
        return l?reversed(b):b
    }
    if(k=="a:5" && f=="c:List.replace" lo){
        equalityInstance();a=seq(d+1);i=firstIndex(a,element(d+1));v=element(d+1)
        return make(len[a],cond(bin("INDEX","==",i),v,body[a]))
    }
    if(k=="a:4" && f=="c:List.insert" lo){
        equalityInstance();v=element(d+1);a=seq(d+1)
        i=bin(firstIndex(a,v),"<",len[a])
        b=append(make("@N(1)",v),a)
        return make(cond(i,len[a],len[b]),cond(i,body[a],body[b]))
    }
    if(k=="a:4" && (f=="c:List.set" lo || f=="c:List.insertIdx" lo)){
        a=seq(d+1);i=nat(d+1);v=element(d+1)
        if(f=="c:List.set" lo)return make(len[a],cond(bin("INDEX","==",i),v,body[a]))
        l=cond(bin(i,"<=",len[a]),plus(len[a],"@N(1)"),len[a])
        b=cond(bin("INDEX","==",i),v,get(a,bin("INDEX","-","@N(1)")))
        return make(l,cond(bin("INDEX","<",i),body[a],b))
    }
    if(k=="a:4" && f=="c:List.takeD" lo){
        i=nat(d+1);a=seq(d+1);v=element(d+1)
        return make(i,cond(bin("INDEX","<",len[a]),body[a],v))
    }
    if(k=="a:3" && (f=="c:List.rdrop" lo || f=="c:List.rtake" lo)){
        a=seq(d+1);i=nat(d+1)
        l=minus(len[a],i)
        if(f=="c:List.rdrop" lo)return make(l,body[a])
        return make(cond(bin(i,"<",len[a]),i,len[a]),get(a,plus(l,"INDEX")))
    }
    if(k=="a:4" && f=="c:List.dropSlice" lo){
        i=nat(d+1);v=nat(d+1);a=seq(d+1)
        l=plus(cond(bin(i,"<",len[a]),i,len[a]),minus(len[a],plus(i,v)))
        return make(l,get(a,cond(bin("INDEX","<",i),"INDEX",plus("INDEX",v))))
    }
    if(k=="a:3" && (f=="c:List.take" lo || f=="c:List.drop" lo)){
        i=nat(d+1);a=seq(d+1)
        if(f=="c:List.take" lo)return make(cond(bin(i,"<",len[a]),i,len[a]),body[a])
        return make(minus(len[a],i),get(a,plus(i,"INDEX")))
    }
    return fail("sequence-operation")
}
function member(a,v){
    return "(exists (@N j) { " bin(bin("j","<",len[a]),"&&",bin(get(a,"j"),"==",v)) " })"
}
function segment(a,b,suffix,top,   c,idx,i,x,y){
    c=bin(len[a],"<=",len[b])
    if(len[a]=="@N(0)")return c
    idx=top?"item":"j"
    i=suffix?plus(bin(len[b],"-",len[a]),idx):idx
    x=bin(idx,"<",len[a])
    y=bin(x,"->",bin(get(a,idx),"==",get(b,i)))
    if(top)args=args ", @N item"
    else y="(forall (@N j) { " y " })"
    return bin(c,"&&",y)
}
function related(r,x,y){
    return bin("contains(" r ", " x ")","&&","contains(at(" r ", " x "), " y ")")
}
function pairs(a,top,r,adjacent,   i,j,x,y){
    i=top?"first":"i";j=top?"second":"j"
    if(adjacent)j=plus(i,"@N(1)")
    x=bin(j,"<",len[a])
    if(!adjacent)x=bin(bin(i,"<",j),"&&",x)
    y=r~/^r/?related(r,get(a,i),get(a,j)):bin(get(a,i),r?r:"!=",get(a,j))
    y=bin(x,"->",y)
    if(!top)return "(forall (@N i" (adjacent?"":", @N j") ") { " y " })"
    args=args ", @N first" (adjacent?"":", @N second")
    return y
}
function infix(a,b,   fits,point){
    fits=bin(plus("offset",len[a]),"<=",len[b])
    point=bin(get(a,"j"),"==",get(b,plus("offset","j")))
    point=bin(bin("j","<",len[a]),"->",point)
    return "(exists (@N offset) { " bin(fits,"&&","(forall (@N j) { " point " })") " })"
}
# An embedding picks a distinct target position for each source position.
# Order is required for Sublist. Equal finite lengths make an injection
# bijective for Perm. Subperm preserves multiplicities without order.
function embedding(a,b,relation,   sizes,bounds,matchAt,distinctAt,positions,bodyAt){
    sizes=bin("size(positions)","==",len[a])
    if(relation=="c:List.Perm" lo)sizes=bin(sizes,"&&",bin(len[a],"==",len[b]))
    bounds=bin("at(positions, i)","<",len[b])
    matchAt=bin(get(a,"i"),"==",get(b,"at(positions, i)"))
    bodyAt=bin(bin("i","<",len[a]),"->",bin(bounds,"&&",matchAt))
    distinctAt=bin("at(positions, i)",relation=="c:List.Sublist" lo?"<":"!=","at(positions, j)")
    positions=bin(bin(bin("i","<","j"),"&&",bin("j","<",len[a])),"->",distinctAt)
    return "(exists (@Seq<@N> positions) { " bin(sizes,"&&",bin("(forall (@N i) { " bodyAt " })","&&",
        "(forall (@N i, @N j) { " positions " })")) " })"
}
function boolean(d,    k,f,a,b,start){
    if(bad || d>22)return fail("depth")
    k=t[pos++]
    if(k=="c:Bool.true" || k=="c:Bool.false")return substr(k,8)
    f=t[pos++]
    if(k=="a:2" && (f=="c:Option.isSome" lo || f=="c:Option.isNone" lo)){
        carrier();a=optionalValue(d+1)
        return f=="c:Option.isSome" lo?present[a]:"(!" present[a] ")"
    }
    if(k=="a:1" && f~/^v:/){
        a=reference("q",f);b=element(d+1)
        return "contains(" a ", " b ")"
    }
    if((k=="a:3" && (f=="c:List.all" lo || f=="c:List.any" lo)) ||
       (arrayView && k=="a:5" && (f=="c:Array.all" lo || f=="c:Array.any" lo))){
        carrier();start=pos;a=seq(d+1);b=value("q")
        if(k=="a:5")fullRange(start,pos-1)
        if(f=="c:List.all" lo || f=="c:Array.all" lo)
            return "(forall (@N j) { " bin(bin("j","<",len[a]),"->",testAt(a,b,"j","predicate")) " })"
        return "(exists (@N j) { " bin(bin("j","<",len[a]),"&&",testAt(a,b,"j","predicate")) " })"
    }
    if(k=="a:1" && f=="c:Bool.not")return "(!" boolean(d+1) ")"
    if(k=="a:2" && (f=="c:Bool.or" || f=="c:Bool.and")){
        a=boolean(d+1);b=boolean(d+1)
        return bin(a,f=="c:Bool.or"?"||":"&&",b)
    }
    if(k=="a:2" && f=="c:List.isEmpty" lo){
        carrier();a=seq(d+1)
        return bin(len[a],"==","@N(0)")
    }
    if(k!="a:4")return fail("boolean-operation")
    if(f=="c:BEq.beq" lo && t[pos]~/^v:/){
        carrier();equalityInstance();a=element(d+1);b=element(d+1)
        return bin(a,"==",b)
    }
    if(f=="c:List.beq" lo || f=="c:BEq.beq" lo){
        if(f=="c:BEq.beq" lo){listtype();need("a:2");need("c:List.instBEq" lo)}
        carrier();equalityInstance();a=seq(d+1);b=seq(d+1)
        return compareLists(a,b,"==",0)
    }
    if(f=="c:List.contains" lo || f=="c:List.elem" lo){
        carrier();equalityInstance()
        if(f=="c:List.contains" lo){a=seq(d+1);b=element(d+1)}
        else{b=element(d+1);a=seq(d+1)}
        return member(a,b)
    }
    return fail("boolean-operation")
}
function prop(d,top,   start,result,rule,name,outer,ty){
    start=locals
    outer=domain
    # Read the declared type, even if its universe coincides with another.
    ty=typeAt(t[pos+2])
    if(t[pos+2]=="a:1" && t[pos+3]~/^c:List@/)ty=typeAt(t[pos+4])
    if(ty)useType(ty)
    result=readProp(d,top)
    useType(outer)
    while(!bad && locals>start){
        name="aux" locals;rule=defs[locals]
        gsub(/RESULT/,name,rule)
        result="(forall (" sorts[locals] " " name ") { " bin(rule,"->",result) " })"
        locals--
    }
    return result
}
# Quantifier domains are read at the current de Bruijn depth. Exists
# repeats the entire domain in its lambda, before introducing the witness.
function quantified(d,exists,   begin,end,k,sort,ty,i,bodyProp,premise){
    begin=pos
    if(t[pos]=="c:Nat"){
        ty=1;k="n";sort="@N";pos++
        if(exists && exists!="c:Exists@[1]")return fail("quantifier-type")
    }else{
        if((ty=typeAt(t[pos]))){
            k="e";sort="@Z";pos++
        }else if(t[pos]=="a:1" && t[pos+1]~/^c:List@/ && (ty=(natList?1:typeAt(t[pos+2])))){
            useType(ty);listtype();k="s";sort=sequenceSort
        }else{
            if(exists)return fail("quantifier-type")
            premise=prop(d+1,0)
            if(bad)return ""
            role[++bound]="P";proof["P" bound]=""
            bodyProp=prop(d+1,0)
            bound--
            return bin(premise,"->",bodyProp)
        }
        if(exists && exists!="c:Exists" (natList?"@[1]":"@[" universe[ty] "+1]"))return fail("quantifier-type")
        # A quantified element or list could observe an unbounded part
        # of a function. Do not silently restrict that function to a map.
        for(i=1;i<=bound;i++)if(role[i]~/^[qmr]$/)return fail("quantifier-function")
    }
    if(exists){
        end=pos
        if(t[pos++]!~/^l:/)return fail("quantifier-lambda")
        for(i=begin;i<end;i++)need(t[i])
    }
    if(bad)return ""
    role[++bound]=k;resultType[bound]=ty
    bodyProp=prop(d+1,0)
    k=k bound
    bound--
    return "(" (exists?"exists":"forall") " (" sort " " k ") { " bodyProp " })"
}
function readProp(d,top,  k,f,a,b,x,y,sign,start,key,indexKey){
    if(d>20 || bad)return fail("depth")
    if(t[pos]~/^[phs]:/){pos++;return quantified(d)}
    k=t[pos++];f=t[pos++]
    if(k=="a:2" && f~/^c:Exists@/)return quantified(d,f)
    if(k=="a:2" && f~/^v:/){
        x=typeAtRelation(f)
        if(!x)return fail("relation")
        useType(x)
        y=reference("r",f);a=element(d+1);b=element(d+1)
        return related(y,a,b)
    }
    if(k=="a:1" && f=="c:Not")return "(!" prop(d+1,0) ")"
    if(k=="a:2" && (f=="c:And" || f=="c:Or" || f=="c:Iff")){
        a=prop(d+1,0);b=prop(d+1,0)
        if(f=="c:Iff")return bin(bin(a,"->",b),"&&",bin(b,"->",a))
        return bin(a,(f=="c:And"?"&&":"||"),b)
    }
    if(k=="a:4" && (f=="c:LT.lt@[0]" || f=="c:LE.le@[0]")){
        need("c:Nat");need(f=="c:LT.lt@[0]"?"c:instLTNat":"c:instLENat")
        start=pos;a=nat(d+1);indexKey=operandKey(start,pos)
        x=t[pos]=="a:2" && t[pos+1]=="c:List.length" lo
        start=pos+3;b=nat(d+1)
        # A local search witness cannot be reused in another proposition.
        if(!d && !top && x && !locals && (arrayView || f=="c:LT.lt@[0]") && indexKey){
            key=operandKey(start,pos)
            if(key)proof["P" (bound+1)]=(f=="c:LT.lt@[0]"?"":"le:") key "|" indexKey
        }
        return bin(a,(f=="c:LT.lt@[0]"?"<":"<="),b)
    }
    if(k=="a:2" && f=="c:List.Nodup" lo){
        carrier()
        return pairs(seq(d+1),top)
    }
    if(k=="a:3" && (f=="c:List.IsChain" lo || f=="c:List.Pairwise" lo || f=="c:List.Sorted" lo)){
        carrier()
        if(natList && t[pos]~/^l:/){
            pos++;carrier()
            if(t[pos++]!~/^l:/)return fail("relation")
            carrier();need("a:4")
            x=t[pos]=="c:LT.lt@[0]"?"<":"<="
            need(x=="<"?"c:LT.lt@[0]":"c:LE.le@[0]");carrier()
            need(x=="<"?"c:instLTNat":"c:instLENat");need("v:1");need("v:0")
        }else x=value("r")
        a=seq(d+1)
        return pairs(a,top,x,f=="c:List.IsChain" lo)
    }
    if(k=="a:5" && f=="c:Membership.mem@[" u "%2C%20" u "]"){
        carrier();listtype();need("a:1");need("c:List.instMembership" lo);carrier()
        a=seq(d+1);x=element(d+1)
        return member(a,x)
    }
    if((k=="a:4" && f=="c:HasSubset.Subset" lo) || (k=="a:3" && f=="c:List.Disjoint" lo)){
        if(k=="a:4"){listtype();need("a:1");need("c:List.instHasSubset" lo)}
        carrier()
        a=seq(d+1);b=seq(d+1)
        y=member(b,"z")
        x=bin(member(a,"z"),"->",k=="a:4"?y:"(!" y ")")
        if(!top)return "(forall (" elementSort " z) { " x " })"
        args=args ", " elementSort " z"
        return x
    }
    if(k!="a:3")return fail("proposition")
    if((f=="c:Eq@[1]" || f=="c:Ne@[1]") && t[pos]=="c:Bool"){
        pos++;a=boolean(d+1);b=boolean(d+1)
        if(b=="true")x=a
        else if(b=="false")x="(!" a ")"
        else x=bin(bin(a,"->",b),"&&",bin(b,"->",a))
        return f=="c:Eq@[1]"?x:"(!" x ")"
    }
    if(f=="c:List.Sublist" lo || f=="c:List.Perm" lo || f=="c:List.Subperm" lo){
        carrier();a=seq(d+1);b=seq(d+1)
        return embedding(a,b,f)
    }
    if(f=="c:List.IsInfix" lo || f=="c:List.IsRotated" lo){
        carrier();a=seq(d+1);b=seq(d+1)
        if(f=="c:List.IsInfix" lo)return infix(a,b)
        return "(exists (@N offset) { " compareLists(rotate(a,"offset"),b,"==",0) " })"
    }
    if(f=="c:List.IsPrefix" lo || f=="c:List.IsSuffix" lo){
        carrier();a=seq(d+1);b=seq(d+1)
        return segment(a,b,f=="c:List.IsSuffix" lo,top)
    }
    if((f=="c:Eq@[1]" || f=="c:Ne@[1]") && t[pos]=="c:Nat"){
        pos++;a=nat(d+1);b=nat(d+1)
        if(a==b)return fail("reflexive")
        return bin(a,f=="c:Eq@[1]"?"==":"!=",b)
    }
    if(f!="c:Eq" hi && f!="c:Ne" hi)return fail("equality")
    sign=f=="c:Eq" hi?"==":"!="
    if(k=="a:3" && t[pos]=="a:1" && t[pos+1]=="c:Option" lo){
        pos+=2;carrier()
        a=optionalValue(d+1);b=optionalValue(d+1);x=sameOption(a,b)
        return sign=="=="?x:"(!" x ")"
    }
    if(!natList && t[pos]~/^v:/){carrier();a=element(d+1);b=element(d+1);return bin(a,sign,b)}
    listtype();start=pos;a=seq(d+1)
    if(!d && !top && !locals && sign=="!=" && t[pos]=="a:1" && t[pos+1]=="c:List.nil" lo)
        proof["P" (bound+1)]=operandKey(start,pos)
    b=seq(d+1)
    return compareLists(a,b,sign,top)
}
function compareLists(a,b,sign,top,   c,idx,x,y){
    if(bad)return ""
    if(len[a]==len[b] && body[a]==body[b])return fail("reflexive")
    if(len[a]=="@N(0)" || len[b]=="@N(0)" || body[a]==body[b])return bin(len[a],sign,len[b])
    # A universal index must stay inside the negated equality.
    if(sign=="!=")top=0
    c=bin(len[a],"==",len[b])
    idx=top?"item":"j"
    x=bin(idx,"<",len[a])
    if(len[a]!=len[b])x=bin(x,"&&",bin(idx,"<",len[b]))
    y=bin(x,"->",bin(get(a,idx),"==",get(b,idx)))
    if(top)args=args ", @N item"
    else y="(forall (@N j) { " y " })"
    x=len[a]==len[b]?y:bin(c,"&&",y)
    return sign=="!="?"(!" x ")":x
}
function typeAtRelation(x,   k){
    k=bound-substr(x,3)
    return k>=2 && k<=bound && role[k]=="r"?resultType[k]:0
}
# Check token prefixes before descending into an incomplete application.
# Binders take a type and body, applications take a head plus their arguments.
function incomplete(    i,slots){
    slots=1
    for(i=1;i<=total && slots>0;i++){
        if(t[i]~/^a:[0-9]+$/)slots+=substr(t[i],3)
        else if(t[i]~/^[phsjl]:/)slots++
        else if(t[i]~/^[cvnu]:/)slots--
        else return 0
    }
    return slots>0
}
# The projection to lists preserves argument positions for these constants.
# Keep the original tokens for checking proof references. Array-only
# operations with extra index proofs are parsed separately above.
function arrayTokens(    i,at,op){
    for(i=1;i<=total;i++){
        originalToken[i]=t[i]
        if(t[i]!~/^c:Array[.@]/ || !(at=index(t[i],"@[")))continue
        op=substr(t[i],1,at-1)
        if(op=="c:Array.size")op="c:List.length"
        else if(op=="c:Array.instGetElemNatLtSize")op="c:List.instGetElemNatLtLength"
        else if(op=="c:Array.instGetElem?NatLtSize")op="c:List.instGetElem?NatLtLength"
        else if(op=="c:Array.back?")op="c:List.getLast?"
        else if(op=="c:Array.push")op="c:List.concat"
        else if(op=="c:Array.pop")op="c:List.dropLast"
        else if(op=="c:Array.setIfInBounds")op="c:List.set"
        else if(op=="c:Array.eraseIdxIfInBounds")op="c:List.eraseIdx"
        else if(op~/^c:Array(\.(map|replicate|reverse|instMembership|instAppend|erase|count|countP|takeWhile|find\?))?$/)
            sub(/^c:Array/,"c:List",op)
        else continue
        t[i]=op substr(t[i],at)
    }
}
function decode(  hyp,k,a,goal,ty,target){
    if(length($5)>16384)return fail("size")
    total=split($5,t," ")
    arrayView=id~/^array_/
    if(arrayView)arrayTokens()
    if(incomplete())return fail("truncated")
    if(t[1]!~/^[phs]:/)return fail("domain")
    # Concrete Nat has no implicit type parameter. Its first value is
    # de Bruijn level one, and can denote both an index and an element.
    natList=t[2]=="c:Nat" || (t[2]=="a:1" && t[3]=="c:List@[0]" && t[4]=="c:Nat")
    elementSort=natList?"@N":"@Z";sequenceSort="@Seq<" elementSort ">"
    if(natList){pos=1;bound=0}
    else{
        if(t[2]!~/^u:[a-zA-Z0-9_]+\+1$/)return fail("domain")
        role[1]="T";universe[1]=substr(t[2],3,length(t[2])-4)
        pos=3;bound=1
    }
    useType(1);num=options=0;args="";locals=0;beq=lawful=decision=""
    while(!bad && t[pos]~/^[phsj]:/){
        useType(1)
        if(t[pos]~/^j:/){
            if(hyp)return fail("instance")
            ty=typeAt(t[pos+3])
            if(ty)useType(ty)
            pos++;instanceBinder();continue
        }
        pos++
        if(!natList && !hyp && t[pos]~/^u:[a-zA-Z0-9_]+\+1$/){
            role[++bound]="T";universe[bound]=substr(t[pos],3,length(t[pos])-4)
            pos++;continue
        }
        ty=typeAt(t[pos])
        if(t[pos]=="a:1" && t[pos+1]~/^c:List@/)ty=typeAt(t[pos+2])
        if(ty)useType(ty)
        # A predicate is only observed at finitely many element values
        # from the inputs. Its true set on those values is finite. Every
        # such set extends to a predicate by returning false elsewhere.
        if(!hyp && t[pos]~/^p:/ && typeAt(t[pos+1])){
            # Only pairs drawn from the finite input are observed.
            # Each key stores its set of successors. Missing rows are empty.
            if(t[pos+2]~/^p:/ && t[pos+4]=="u:0" && typeAt(t[pos+3],1)==typeAt(t[pos+1])){
                resultType[bound+1]=typeAt(t[pos+1])
                pos+=5;role[++bound]="r"
                args=args (args?", ":"") "@Map<@Z,@Set<@Z>> r" bound
                continue
            }
            target=typeAt(t[pos+2],1)
            if(target || t[pos+2]=="c:Bool"){
                inputType[bound+1]=typeAt(t[pos+1])
                resultType[bound+1]=target?target:inputType[bound+1]
                pos+=3;role[++bound]=target?"m":"q"
                args=args (args?", ":"") (target?"@Map<@Z,@Z> m":"@Set<@Z> q") bound
                continue
            }
        }
        # Later universal data arguments remain parameters. Earlier
        # premises cannot refer to them and retain their original scope.
        if(t[pos]=="c:Nat"){pos++;k="n"}
        else if(!natList && t[pos]=="v:" (bound-domain)){carrier();k="e"}
        else if(t[pos]=="a:1" && t[pos+1]=="c:List" lo){listtype();k="s"}
        else{
            proof["P" (bound+1)]=""
            a=prop(0,0)
            hyp=hyp?bin(hyp,"&&",a):a
            role[++bound]="P";continue
        }
        role[++bound]=k
        resultType[bound]=domain
        args=args (args?", ":"") (k=="e"?"@Z ":(k=="n"?"@N ":sequenceSort " ")) k bound
    }
    if(!args)return fail("binder")
    if(beq && !lawful)return fail("equality-instance")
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
    else {
        if(postpone!="" && arrayView && $5~/c:Array\.(instHAppendList|eraseIdxIfInBounds)@/)
            print $3 > postpone
        print $3 "\t" line
    }
}
