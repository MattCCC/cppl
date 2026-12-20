# Decode polymorphic Finset statements at the mathematical integer carrier.
# A set term is a predicate template in X. Only top-level positive conclusions
# may move a universal point out to the law parameter list.
BEGIN {
    FS="\t"
    op["Union.union"]="Union"
    op["Inter.inter"]="Inter"
    op["SDiff.sdiff"]="SDiff"
}
function fail(s){ if(!bad) bad=s; return "" }
function need(x){ if(t[pos++]!=x) fail("type-or-instance") }
function atvar(v){ return "v:" (bound-v) }
function carrier(){ need(atvar(1)) }
function decision(){ if(!dec) fail("no-decision"); need(atvar(dec)) }
function settype(){ need("a:1"); need("c:" family lo); carrier() }
function inst(name,eq){
    if(family=="Set") eq=0
    need(eq?"a:2":"a:1")
    need("c:" family ".inst" name lo); carrier()
    if(eq) decision()
}
function bin(a,s,b){
    if(length(a)+length(b)>820) return fail("size")
    if(s=="->" && (a=="false" || b=="false"))return "((!" a ") || " b ")"
    return "(" a " " s " " b ")"
}
function iff(a,b){
    if(a==b)return fail("reflexive")
    return bin(bin(a,"->",b),"&&",bin(b,"->",a))
}
function point(a,x){gsub(/X/,x,a);return a}
function value(kind,   idx,s){
    s=t[pos++]
    if(s!~/^v:[0-9]+$/) return fail("variable")
    idx=bound-substr(s,3)
    if(idx<1 || idx>bound || role[idx]!=kind) return fail("role")
    return kind idx
}
function setexpr(d,  a,b,s,f,x,name) {
    if(bad || d>22) return fail("depth")
    if(t[pos]~/^v:/) return "contains(" value("s") ", X)"
    s=t[pos++]; f=t[pos++]
    if(family=="Set" && s=="a:1" && f=="c:Set.univ" lo) {
        carrier(); return "true"
    }
    if(family=="Set" && s=="a:3" && f=="c:HasCompl.compl" lo) {
        settype(); inst("HasCompl",0)
        return "(!" setexpr(d+1) ")"
    }
    if(s=="a:2" && f=="c:EmptyCollection.emptyCollection" lo) {
        settype(); inst("EmptyCollection",0); return "false"
    }
    if(s=="a:4" && f=="c:Finset.erase" lo) {
        carrier(); decision()
        a=setexpr(d+1); x=value("e")
        return bin(a,"&&",bin("X","!=",x))
    }
    if(s=="a:4" && f=="c:Singleton.singleton" two) {
        carrier(); settype(); inst("Singleton",0)
        return bin("X","==",value("e"))
    }
    if(s=="a:5" && f=="c:Insert.insert" two) {
        carrier(); settype(); inst("Insert",1)
        x=value("e"); a=setexpr(d+1)
        return bin(bin("X","==",x),"||",a)
    }
    for(name in op) if(s=="a:4" && f=="c:" name lo) {
        settype(); inst(op[name],1)
        a=setexpr(d+1); b=setexpr(d+1)
        if(f=="c:SDiff.sdiff" lo) b="(!" b ")"
        return bin(a,(f=="c:Union.union" lo?"||":"&&"),b)
    }
    return fail("set-operation")
}
function prop(d,top,    s,f,a,b,x,eq) {
    if(bad || d>18) return fail("depth")
    s=t[pos++];f=t[pos++]
    if(s=="a:1" && f=="c:Not")return "(!" prop(d+1,0) ")"
    if(s=="a:2" && (f=="c:Or" || f=="c:And" || f=="c:Iff")){
        a=prop(d+1,0);b=prop(d+1,0)
        if(f=="c:Iff") return iff(a,b)
        return bin(a,(f=="c:And"?"&&":"||"),b)
    }
    if(s=="a:5" && f=="c:Membership.mem" two) {
        carrier(); settype(); inst("Membership",0)
        a=setexpr(d+1);x=value("e")
        return point(a,x)
    }
    eq=(s=="a:3" && f=="c:Eq" hi)
    if((eq || (s=="a:3" && f=="c:Ne" hi)) && t[pos]==atvar(1)){
        carrier();a=value("e");b=value("e")
        return bin(a,eq?"==":"!=",b)
    }
    if(eq || (s=="a:4" && f=="c:HasSubset.Subset" lo)){
        settype()
        if(!eq) inst("HasSubset",0)
        a=setexpr(d+1); b=setexpr(d+1)
        if(a==b) return fail("reflexive")
        x=top?"item":"k"
        a=point(a,x); b=point(b,x)
        a=eq?iff(a,b):bin("(!" a ")","||",b)
        if(top) {args=args ", @Z item"; return a}
        return "(forall (@Z k) { " a " })"
    }
    return fail("proposition")
}
function decode(  u,kind,hyp,goal,a){
    total=split($5,t," ")
    if(t[1]!~/^[phs]:/ || t[2]!~/^u:[a-zA-Z0-9_]+\+1$/)return fail("domain")
    u=substr(t[2],3,length(t[2])-4)
    lo="@[" u "]";hi="@[" u "+1]";two="@[" u "%2C%20" u "]"
    pos=3;bound=1;role[1]="T";dec=0;hyp="";args=""
    while(!bad && t[pos]~/^[phsj]:/){
        kind=t[pos++]
        if(kind~/^j:/) {
            if(args!="" || dec) return fail("instance")
            need("a:1");need("c:DecidableEq" hi);carrier()
            dec=++bound;role[bound]="D";continue
        }
        if(!hyp && (t[pos]==atvar(1) || (t[pos]=="a:1" && t[pos+1]=="c:" family lo))) {
            if(t[pos]==atvar(1)) { carrier();kind="e" }
            else { settype();kind="s" }
            role[++bound]=kind
            args=args (args?", ":"") (kind=="e"?"@Z ":"@Set<@Z> ") kind bound
        } else {
            a=prop(0,0)
            hyp=hyp?bin(hyp,"&&",a):a
            role[++bound]="P"
        }
    }
    if(!args) return fail("binder")
    goal=prop(0,1)
    if(pos!=total+1) return fail("trailing")
    return "law math_" family "_" id "(" args ")" (hyp?" expects (" hyp ")":"") " proves (" goal ");"
}
{
    if($2!="lean" || $3!~/^(Finset|Set)\.[A-Za-z0-9_]+$/ || NF!=7 || $1!="D1") exit 2
    split($3,path,".");family=path[1];id=path[2];bad=""
    line=decode()
    if(length(line)>2000)bad="size"
    if(bad) print $3,bad > rejected
    else print $3 "\t" line
}
