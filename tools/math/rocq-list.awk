# Native Rocq list operations. Loaded before list.awk for its bounded
# pointwise sequence representation. Each signature includes the erased
# carrier argument T and fixes the exact order of the remaining operands.
BEGIN {
    rsD="Corelib.Init.Datatypes."
    rsS="c:Stdlib.Lists.List."
    rsL="c:Corelib.Lists.ListDef."
    rsM="c:mathcomp.boot.seq."
    rsN="c:mathcomp.boot.ssrnat."
    rsOp["k:" rsD "list:0:1"]="sT nil"
    rsOp["k:" rsD "list:0:2"]="sTes cons"
    rsOp["c:" rsD "app"]=rsOp[rsM "cat"]="sTss cat"
    rsOp["c:" rsD "length"]=rsOp[rsM "size"]="nTs size"
    rsOp[rsS "rev"]=rsOp[rsM "rev"]="sTs rev"
    rsOp[rsL "firstn"]=rsOp[rsM "take"]="sTns take"
    rsOp[rsL "skipn"]=rsOp[rsM "drop"]="sTns drop"
    rsOp[rsM "rot"]="sTns rot"
    rsOp[rsM "rcons"]="sTse rcons"
    rsOp[rsM "belast"]="sTes belast"
    rsOp[rsL "repeat"]="sTen repeat"
    rsOp[rsM "nseq"]="sTne nseq"
    rsOp[rsL "nth"]="eTnse nth"
    rsOp[rsM "nth"]="eTesn nthD"
    rsOp[rsM "last"]="eTes last"
    rsOp[rsS "last"]="eTse lastD"
    rsOp[rsM "head"]=rsOp[rsS "hd"]="eTes head"
    rsOp[rsM "behead"]=rsOp[rsS "tl"]="sTs tail"
    rsOp[rsS "In"]="pTes in"
    rsOp["k:" rsD "nat:0:2"]="nn succ"
    rsOp["c:Corelib.Init.Nat.add"]=rsOp[rsN "addn"]="nnn +"
    rsOp["c:Corelib.Init.Nat.sub"]=rsOp[rsN "subn"]="nnn -"
    rsOp["c:Corelib.Init.Nat.min"]="nnn min"
    rsOp["i:Corelib.Init.Peano.le:0"]="pnn <="
    rsOp["c:Corelib.Init.Peano.lt"]="pnn <"
    rsOp["c:Corelib.Init.Peano.ge"]="pnn >="
    rsOp["c:Corelib.Init.Peano.gt"]="pnn >"
    rsOp["c:" rsD "is_true"]="pb true"
    rsOp[rsN "leq"]="bnn <="
    rsOp["c:Corelib.Init.Logic.not"]="pp not"
    rsOp["i:Corelib.Init.Logic.and:0"]="ppp &&"
    rsOp["i:Corelib.Init.Logic.or:0"]="ppp ||"
    rsOp["c:Corelib.Init.Logic.iff"]="ppp =="
}
function rsType(){
    if(t[pos]=="i:" rsD "nat:0"){pos++;return "n"}
    if(!domain)return ""
    if(t[pos]=="v:" (bound-domain)){pos++;return "e"}
    if(t[pos]=="a:1" && t[pos+1]=="i:" rsD "list:0"){
        pos+=2;need("v:" (bound-domain));return "s"
    }
    return ""
}
function rsAt(s,i,v){
    return cond(bin(i,"<",len[s]),get(s,i),v)
}
function rsLast(s,v){
    return cond(bin(len[s],"==","@N(0)"),v,get(s,bin(len[s],"-","1")))
}
function rsTerm(k,d,top,   ar,f,sig,op,a,b,c,x,y){
    if(bad || d>22)return fail("depth")
    if(k~/^[sen]$/ && t[pos]~/^v:/){
        a=value(k)
        if(k=="s")return make("size(" a ")","at(" a ", INDEX)")
        return a
    }
    ar=t[pos++]
    if(k=="n" && ar=="k:" rsD "nat:0:1")return "@N(0)"
    f=t[pos++]
    if(k=="p" && ar=="a:3" && f=="i:Corelib.Init.Logic.eq:0"){
        x=rsType()
        if(!x)return fail("equality-type")
        a=rsTerm(x,d+1);b=rsTerm(x,d+1)
        if(x=="s")return compareLists(a,b,"==",top)
        return bin(a,"==",b)
    }
    if(!(f in rsOp))return fail("operation")
    sig=rsOp[f];op=substr(sig,index(sig," ")+1);sig=substr(sig,1,index(sig," ")-1)
    if(substr(sig,1,1)!=k || ar!="a:" (length(sig)-1))return fail("signature")
    sig=substr(sig,2)
    if(substr(sig,1,1)=="T"){
        if(!domain)return fail("type")
        need("v:" (bound-domain));sig=substr(sig,2)
    }
    if(length(sig)>0)a=rsTerm(substr(sig,1,1),d+1)
    if(length(sig)>1)b=rsTerm(substr(sig,2,1),d+1)
    if(length(sig)>2)c=rsTerm(substr(sig,3,1),d+1)
    if(bad)return ""
    if(op=="nil")return make("@N(0)","@Z(0)")
    if(op=="cons")return append(make("@N(1)",a),b)
    if(op=="cat")return append(a,b)
    if(op=="size")return len[a]
    if(op=="rev")return reversed(a)
    if(op=="repeat")return make(b,a)
    if(op=="nseq")return make(a,b)
    if(op=="rcons")return make(plus(len[a],"@N(1)"),cond(bin("INDEX","==",len[a]),b,body[a]))
    if(op=="belast")return make(len[b],cond(bin("INDEX","==","@N(0)"),a,get(b,bin("INDEX","-","1"))))
    if(op=="tail"){b=a;a="@N(1)";op="drop"}
    if(op=="take" || op=="drop" || op=="rot"){
        if(op!="drop")x=make(cond(bin(a,"<",len[b]),a,len[b]),body[b])
        if(op!="take")y=make(minus(len[b],a),get(b,plus("INDEX",a)))
        if(op=="rot")return append(y,x)
        return op=="take"?x:y
    }
    if(op=="nth")return rsAt(b,a,c)
    if(op=="nthD")return rsAt(b,c,a)
    if(op=="head")return rsAt(b,"@N(0)",a)
    if(op=="last")return rsLast(b,a)
    if(op=="lastD")return rsLast(a,b)
    if(op=="in")return member(b,a)
    if(op=="succ")return plus(a,"@N(1)")
    if(op=="-")return minus(a,b)
    if(op=="min")return cond(bin(a,"<",b),a,b)
    if(op=="not")return "(!" a ")"
    if(op=="true")return a
    return bin(a,op,b)
}
function rsDecode(   k,a,hyp,goal){
    if(length($5)>16384)return fail("size")
    if($5!~/^(p:[^ ]+ i:Corelib\.Init\.Datatypes\.nat:0 )?p:[^ ]+ x:sort /)return fail("carrier")
    total=split($5,t," ");pos=1;num=bound=domain=0;args=""
    while(t[pos]~/^p:/ && !bad){
        pos++
        if(t[pos]=="x:sort"){
            if(domain)return fail("carrier")
            pos++;domain=++bound;role[bound]="T";continue
        }
        k=rsType()
        if(k==""){
            a=rsTerm("p",0,0)
            hyp=hyp?bin(hyp,"&&",a):a
            role[++bound]="P";continue
        }
        role[++bound]=k;resultType[bound]=domain
        args=args (args?", ":"") (k=="e"?"@Z ":(k=="n"?"@N ":"@Seq<@Z> ")) k bound
    }
    if(!domain || !args)return fail("binder")
    goal=rsTerm("p",0,1)
    if(pos!=total+1)return fail("trailing")
    return "law math_List_" id "(" args ")" (hyp?" expects (" hyp ")":"") " proves (" goal ");"
}
$2=="rocq" {
    if($1!="D1" || NF!=7 || $3!~/^(Stdlib\.Lists\.List|mathcomp\.boot\.seq)\.[A-Za-z0-9_]+$/)exit 2
    id=substr(rocqList($3),6)
    bad="";line=rsDecode()
    if(length(line)>2000)bad="size"
    if(bad)print "List." id,bad > rejected
    else print "List." id "\t" line
    next
}
