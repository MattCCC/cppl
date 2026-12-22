# Lean Init UInt{8,16,32,64} and Int{8,16,32,64}. Decode elaborated
# applications only. Model values as bounded mathematical integers, never
# as native signed operators. All term builders return exact @Z values.
BEGIN {
    FS="\t"
    wm[8]="@Z(256)";wh[8]="@Z(128)"
    wm[16]="@Z(65536)";wh[16]="@Z(32768)"
    wm[32]="@Z(4294967296)";wh[32]="@Z(2147483648)"
    wm[64]="(@Z(4294967296) * @Z(4294967296))"
    wh[64]="(@Z(2147483648) * @Z(4294967296))"
    wop["Add"]="+";wop["Sub"]="-";wop["Mul"]="*";wop["Div"]="/";wop["Mod"]="%"
}
function wfail(reason){if(!wbad)wbad=reason;return ""}
function wneed(s){if(wt[wp++]!=s)wfail("type-or-instance")}
function wfixed(s){return s~/^U?Int(8|16|32|64)$/}
function wtype(s){return s=="Nat" || s=="Int" || wfixed(s)}
function wwidth(s){sub(/^U?Int/,"",s);return s}
function wsigned(s){return s~/^Int[0-9]/}
function wbin(a,op,b){return "(" a " " op " " b ")"}
function wif(p,a,b){return "(" p " ? " a " : " b ")"}
function wneg(a){return wbin("@Z(0)","-",a)}
function wmin(ty){return wsigned(ty)?wneg(wh[wwidth(ty)]):"@Z(0)"}
function wtop(ty){return (wsigned(ty)?wh[wwidth(ty)]:wm[wwidth(ty)])}
function wmax(ty){return wbin(wtop(ty),"-","@Z(1)")}
function wref(s,ty,    j){
    if(s!~/^v:[0-9]+$/)return wfail("reference")
    j=wn-substr(s,3)
    if(j<1 || j>wn || wk[j]!=ty)return wfail("binder-type")
    return wv[j]
}
function wsize(ty){return wm[wwidth(ty)]}
# Centered residue in [-m/2,m/2). C++L % has the dividend's sign.
function wwrap(a,ty,nonneg,    m,h,b) {
    m=wsize(ty);h=wh[wwidth(ty)]
    if(!wsigned(ty)){
        if(nonneg)return wbin(a,"%",m)
        return wbin(wbin(wbin(a,"%",m),"+",m),"%",m)
    }
    b=wbin(a,"%",m)
    return wbin(wbin(wbin(b,"+",wbin(m,"+",h)),"%",m),"-",h)
}
function wcast(a,src,dst,    p,q,m,h){
    if(src==dst)return a
    if(dst=="Int" || dst=="Nat")return a
    if(src=="Nat" || src=="Int")return wwrap(a,dst,src=="Nat")
    p=wwidth(src)+0;q=wwidth(dst)+0
    if(p<q && (!wsigned(src) || wsigned(dst)))return a
    if(p==q && !wsigned(src))
        return wif(wbin(a,"<",wtop(dst)),a,wbin(a,"-",wsize(dst)))
    if(p<=q && !wsigned(dst))
        return wif(wbin(a,"<","@Z(0)"),wbin(a,"+",wsize(dst)),a)
    return wwrap(a,dst,!wsigned(src))
}
function warith(a,b,cls,ty,    raw,m,h,zero){
    if(length(a)+length(b)>1350)return wfail("size")
    raw=wbin(a,wop[cls],b)
    if(cls=="Div" || cls=="Mod"){
        if(ty=="Int")return wfail("euclidean-operation")
        if(wsigned(ty) && cls=="Div")
            raw=wif(wbin(wbin(a,"==",wmin(ty)),"&&",wbin(b,"==",wneg("@Z(1)"))),wmin(ty),raw)
        return wif(wbin(b,"==","@Z(0)"),cls=="Div"?"@Z(0)":a,raw)
    }
    if(ty=="Int")return raw
    if(ty=="Nat")return cls=="Sub"?wif(wbin(a,"<",b),"@Z(0)",raw):raw
    m=wsize(ty);h=wtop(ty)
    if(cls=="Mul")return wwrap(raw,ty,!wsigned(ty))
    # Two canonical inputs need at most one correction for + and -.
    if(!wsigned(ty)){
        if(cls=="Sub")return wif(wbin(a,"<",b),wbin(raw,"+",m),raw)
        return wif(wbin(raw,"<",m),raw,wbin(raw,"-",m))
    }
    return wif(wbin(raw,"<",wmin(ty)),wbin(raw,"+",m),
               wif(wbin(raw,"<",h),raw,wbin(raw,"-",m)))
}
function wlit(s){
    if(s!~/^n:[0-9]+$/ || length(s)>11)return wfail("literal")
    return "@Z(" substr(s,3) ")"
}
function wnumber(ty,d,    start,n,a,j){
    wneed("c:" ty);start=wp
    if(wt[wp]~/^n:/)a=wlit(wt[wp++])
    else a=wterm("Nat",d+1)
    n=wp-start
    wneed("a:1");wneed("c:" (ty=="Nat"?"instOfNatNat":(ty=="Int"?"instOfNatInt":ty ".instOfNat")))
    for(j=0;j<n;j++)wneed(wt[start+j])
    if(!wfixed(ty))return a
    if(wt[start]~/^n:/ && substr(wt[start],3)+0 < 2^(wwidth(ty)-wsigned(ty)))return a
    return wwrap(a,ty,1)
}
function wterm(ty,d,    s,f,src,op,k,a,b,j,lo,hi){
    if(wbad || d>22)return wfail("depth")
    if(!wtype(ty))return wfail("term-type")
    s=wt[wp++]
    if(s~/^v:/)return wref(s,ty)
    if(s~/^c:U?Int(8|16|32|64)\.size$/ && ty=="Nat"){
        split(substr(s,3),k,".");return wsize(k[1])
    }
    if(wfixed(ty) && s=="c:" ty ".maxValue")return wmax(ty)
    if(wfixed(ty) && s=="c:" ty ".minValue")return wmin(ty)
    f=wt[wp++]
    if(s=="a:3" && f=="c:OfNat.ofNat@[0]")return wnumber(ty,d)
    if(s=="a:6" && f~/^c:H(Add|Sub|Mul|Div|Mod)\./){
        op=substr(f,4,index(f,".")-4)
        wneed("c:" ty);wneed("c:" ty);wneed("c:" ty)
        if(f!="c:H" op ".h" op "@[0%2C%200%2C%200]")return wfail("operator")
        wneed("a:2");wneed("c:instH" op "@[0]");wneed("c:" ty)
        if(ty=="Int" || (ty=="Nat" && op~/^(Mod|Div)$/))wneed("c:" ty ".inst" op)
        else wneed("c:inst" op ty)
        a=wterm(ty,d+1);b=wterm(ty,d+1)
        return warith(a,b,op,ty)
    }
    if(s=="a:3" && f=="c:Neg.neg@[0]" && ty!="Nat"){
        wneed("c:" ty)
        wneed("c:" (wsigned(ty)?ty ".instNeg":"instNeg" ty))
        a=wterm(ty,d+1)
        if(ty=="Int")return wneg(a)
        if(wsigned(ty))return wif(wbin(a,"==",wmin(ty)),a,wneg(a))
        return wif(wbin(a,"==","@Z(0)"),a,wbin(wsize(ty),"-",a))
    }
    if(s=="a:3" && f=="c:Complement.complement@[0]" && wfixed(ty)){
        wneed("c:" ty);wneed("c:instComplement" ty)
        a=wterm(ty,d+1)
        return wbin(wsigned(ty)?wneg("@Z(1)"):wmax(ty),"-",a)
    }
    if(s=="a:3" && f=="c:Nat.cast@[0]" && ty=="Int"){
        wneed("c:Int");wneed("c:instNatCastInt");return wterm("Nat",d+1)
    }
    if(s=="a:1" && f~/^c:U?Int(8|16|32|64)\./){
        split(substr(f,3),k,".");src=k[1]
        if(f=="c:" src ".to" ty && ((ty=="Nat" && !wsigned(src)) ||
           (ty=="Int" && wsigned(src)) || wfixed(ty)))
            return wcast(wterm(src,d+1),src,ty)
        if(src==ty && (f=="c:" ty ".ofNat" || (wsigned(ty) && f=="c:" ty ".ofInt"))){
            src=substr(f,index(f,".of")+3)
            return wcast(wterm(src,d+1),src,ty)
        }
    }
    if(s=="a:2" && wfixed(ty) && !wsigned(ty) && f=="c:" ty ".ofNatLT"){
        a=wterm("Nat",d+1)
        if(wref(wt[wp++],"proof")!=wbin(a,"<",wsize(ty)))return wfail("bound-proof")
        return a
    }
    if(s=="a:3" && wsigned(ty) && f=="c:" ty ".ofIntLE"){
        a=wterm("Int",d+1)
        lo=wref(wt[wp++],"proof");hi=wref(wt[wp++],"proof")
        if(lo!=wbin(wmin(ty),"<=",a) || hi!=wbin(a,"<=",wmax(ty)))return wfail("bound-proof")
        return a
    }
    if(s=="a:2" && ty=="Int" && (f=="c:Int.tdiv" || f=="c:Int.tmod")){
        a=wterm(ty,d+1);b=wterm(ty,d+1)
        return wif(wbin(b,"==","@Z(0)"),f=="c:Int.tdiv"?"@Z(0)":a,wbin(a,f=="c:Int.tdiv"?"/":"%",b))
    }
    if(s=="a:2" && ty=="Int" && f=="c:Int.bmod"){
        a=wterm(ty,d+1)
        s=wt[wp++]
        if(s!~/^c:Int(8|16|32|64)\.size$/)return wfail("modulus")
        split(substr(s,3),k,".");return wwrap(a,k[1],0)
    }
    return wfail("term")
}
function wprop(d,   s,f,ty,op,a,b){
    if(d>16 || wbad)return wfail("depth")
    s=wt[wp++];f=wt[wp++]
    if(s=="a:1" && f=="c:Not")return "(!" wprop(d+1) ")"
    if(s=="a:2" && f~/^c:(Or|And|Iff)$/){
        a=wprop(d+1);b=wprop(d+1)
        if(length(a)+length(b)>950)return wfail("size")
        if(f=="c:Iff")return wbin(wbin(a,"==>",b),"&&",wbin(b,"==>",a))
        return wbin(a,f=="c:And"?"&&":"||",b)
    }
    if(s=="a:3" && (f=="c:Eq@[1]" || f=="c:Ne@[1]"))
        op=f=="c:Eq@[1]"?"==":"!="
    else if(s=="a:4" && (f=="c:LE.le@[0]" || f=="c:LT.lt@[0]"))
        op=f=="c:LE.le@[0]"?"<=":"<"
    else return wfail("proposition")
    ty=substr(wt[wp],3)
    if(!wtype(ty))return wfail("relation")
    wneed("c:" ty)
    if(op=="<" || op=="<=")wneed("c:" (ty=="Int"?"Int.":"") "inst" (op=="<"?"LT":"LE") ty)
    a=wterm(ty,0);b=wterm(ty,0)
    if(a==b)return wfail("reflexive")
    return wbin(a,op,b)
}
function wdecode(id,    ty,name,p,args,hyp,goal,part){
    if(id!~/^U?Int(8|16|32|64)\.[A-Za-z0-9_]+$/)return wfail("name")
    wn=0;wp=1;wc=split($5,wt," ")
    while(!wbad && wt[wp]~/^[phs]:/){
        wp++
        ty=substr(wt[wp],3)
        if(wtype(ty)){
            wneed("c:" ty)
            name="x" (wn+1)
            args=args (args?", ":"") "@Z " name
            wk[++wn]=ty;wv[wn]=name
            if(ty=="Int")continue
            p=wbin(wmin(ty),"<=",name)
            if(ty!="Nat")p=wbin(p,"&&",wbin(name,"<",wtop(ty)))
        } else {
            p=wprop(0)
            wk[++wn]="proof";wv[wn]=p
        }
        hyp=hyp (hyp?" && ":"") p
    }
    if(!args)return wfail("binder")
    goal=wprop(0)
    if(wp!=wc+1)return wfail("trailing")
    if(hyp==goal)return wfail("projection")
    sub(/\./,"_",id)
    return "law math_" id "(" args ")" (hyp?" expects (" hyp ")":"") " proves (" goal ");"
}
$1=="D1" && $2=="lean" && $3~/^U?Int(8|16|32|64)\./ {
    if(NF!=7 || $4!~/^Init\.Data\.(SInt|UInt)\./) {
        if(NF!=7)exit 2
        print $3,"module" > rejected
        next
    }
    wbad="";wline=wdecode($3)
    if(length(wline)>2000)wbad="size"
    if(wbad)print $3,wbad > rejected
    else print $3 "\t" wline
    next
}
