# Equality over Nat can be tested using all divisors, or dually all
# multiples. These observations also express divisibility itself by
# inclusion. Never assume that the elements of a bag are nonzero.
function divBase(n,d){
    requireOp(n,"MonoidWithZero.toMulZeroOneClass")
    divMonoid(arg(n,2),d)
}
function divMonoid(n,d){
    requireOp(n,"CommMonoidWithZero.toMonoidWithZero")
    n=arg(n,2);requireOp(n,"CancelCommMonoidWithZero.toCommMonoidWithZero")
    ref(arg(n,2),d,"CancelCommMonoidWithZero")
}
function divNormalized(n,d){
    ref(arg(n,1),d,"T");ref(arg(n,2),d,"CancelCommMonoidWithZero")
    ref(arg(n,3),d,"NormalizedGCDMonoid")
}
function divOp(n,d,    t){
    requireOp(n,multiples?"GCDMonoid.lcm":"GCDMonoid.gcd")
    ref(arg(n,2),d,"CancelCommMonoidWithZero")
    t=arg(n,3);requireOp(t,"NormalizedGCDMonoid.toGCDMonoid")
    divNormalized(t,d)
}
function divScalar(n,d,    t){
    if(op[n]=="var")return ref(n,d,"e")
    check(n,"OfNat.ofNat");ref(arg(n,1),d,"T");t=arg(n,3)
    if(token[arg(n,2)]=="n:0"){
        requireOp(t,"Zero.toOfNat0")
        t=arg(t,2);requireOp(t,"MulZeroClass.toZero")
        t=arg(t,2);requireOp(t,"MulZeroOneClass.toMulZeroClass")
        divBase(arg(t,2),d)
        return zero
    }
    if(token[arg(n,2)]!="n:1")reject("numeral")
    requireOp(t,"One.toOfNat1")
    t=arg(t,2);requireOp(t,"MulOne.toOne")
    t=arg(t,2);requireOp(t,"MulOneClass.toMulOne")
    t=arg(t,2);requireOp(t,"MulZeroOneClass.toMulOneClass")
    divBase(arg(t,2),d)
    return one
}
function divTest(k,x,   a,b){
    a=multiples?x:k;b=multiples?k:x
    return bin(cond(bin(a,"==",zero),b,bin(b,"%",a)),"==",zero)
}
function divBag(n,d,k,   x,y){
    x="value" ++fresh
    y=positive(countAt(n,d,x))
    return quant("forall","@N",x,bin(y,"==>",divTest(k,x)))
}
function divView(n,d,k,    f,x,y,t,i){
    f=op[n]
    if(f==(multiples?"Multiset.lcm":"Multiset.gcd")){
        divNormalized(n,d)
        return divBag(arg(n,4),d,k)
    }
    if(f~/^GCDMonoid\.(gcd|lcm)$/){
        divOp(n,d)
        x=divView(arg(n,4),d,k);y=divView(arg(n,5),d,k)
        return bin(x,"&&",y)
    }
    if(f=="Multiset.fold"){
        divOp(arg(n,2),d)
        t=multiples?"Lcm":"Gcd"
        i=arg(n,3);requireOp(i,"instCommutative" t);divNormalized(i,d)
        i=arg(n,4);requireOp(i,"instAssociative" t);divNormalized(i,d)
        if(divScalar(arg(n,5),d)!=(multiples?one:zero))reject("div-unit")
        return divBag(arg(n,6),d,k)
    }
    if(f=="DFunLike.coe"){
        t=arg(n,1);check(t,"MonoidWithZeroHom")
        divBase(arg(t,3),d);divBase(arg(t,4),d)
        t=arg(n,4);requireOp(t,"MonoidWithZeroHom.funLike")
        divBase(arg(t,3),d);divBase(arg(t,4),d)
        t=arg(n,5);check(t,"normalize")
        ref(arg(t,2),d,"CancelCommMonoidWithZero")
        t=arg(t,3);requireOp(t,"NormalizedGCDMonoid.toNormalizationMonoid")
        divNormalized(t,d)
        return divView(arg(n,6),d,k)
    }
    return divTest(k,divScalar(n,d))
}
function divProp(n,d,top,    f,a,b,t,k,x,y){
    f=op[n];ref(arg(n,1),d,"T")
    a=last(n,1);b=last(n,0)
    if(f=="Dvd.dvd"){
        t=arg(n,2);requireOp(t,"semigroupDvd")
        t=arg(t,2);requireOp(t,"SemigroupWithZero.toSemigroup")
        t=arg(t,2);requireOp(t,"MonoidWithZero.toSemigroupWithZero")
        divMonoid(arg(t,2),d)
        if(multiples){t=a;a=b;b=t}
        if(op[a]=="var")return divView(b,d,divScalar(a,d))
    }else if(op[a]~/^(var|OfNat.ofNat)$/ && op[b]~/^(var|OfNat.ofNat)$/)
        return bin(divScalar(a,d),f=="Eq"?"==":"!=",divScalar(b,d))
    k="probe" ++fresh
    x=divView(a,d,k);y=divView(b,d,k)
    if(f=="Dvd.dvd")return every(k,bin(x,"==>",y),top)
    if(f=="Ne")return neg(every(k,iff(x,y),0))
    return every(k,iff(x,y),top)
}
