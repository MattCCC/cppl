# Recognize the operation and the dictionary independently. An operator
# with a matching name alone cannot justify changing the traversal order.
function foldLambda(n,d,t,r,    a,b,w,u,i,f,k){
    a=ref(arg(t,1),d,"T")
    i=arg(t,2);check(i,"lambda")
    b=ref(arg(i,1),d+1,"T")
    f=arg(i,2);u=element(last(n,1),d)
    if(op[f]=="var" && ar[f]==2){
        if(token[arg(f,1)]!="v:0" || token[arg(f,2)]!="v:1")reject("fold-swap")
        k=ref(arg(f,0),d+2,"weight")
        w=r?"RightCommutative":"LeftCommutative"
        if(orientation[k]!=w)reject("fold-orientation")
        if(op[n]~/^Multiset\.fold[lr]$/){
            i=arg(n,4)
            requireOp(i,"inst" (r?"Left":"Right") "CommutativeOf" w)
            ref(arg(i,4),d,w)
            if(ref(arg(i,3),d,"weight")!=k || operation[slot(arg(i,4),d)]!=k)reject("fold-instance")
        }else if(op[n]!="List.foldl")reject("fold-instance")
        return bin(u,"+",aggregate(last(n,0),d,0,mapValue(k,"~","~")))
    }
    if(a!=b || token[last(f,1)]!="v:1" || token[last(f,0)]!="v:0")reject("fold-operands")
    if(extrema)return extremumFold(n,d,f,u)
    if(op[n]!~/^Multiset\.fold[lr]$/ || op[f]!~/^(HAdd\.hAdd|HMul\.hMul)$/)reject("fold-operator")
    return monoidFold(n,d,f,u,r)
}
function extremumFold(n,d,f,u,    t,w,i,k){
    t=dual?"Min":"Max";w=dual?"SemilatticeInf":"SemilatticeSup"
    check(f,dual?"Min.min":"Max.max")
    i=arg(f,2);requireOp(i,w ".to" t)
    k=ref(arg(i,2),d+2,w)
    if(u!=zero)reject("fold-limit")
    if(op[n]=="Multiset.fold"){
        requireOp(arg(n,3),"instCommutative" t "_mathlib")
        requireOp(arg(n,4),"instAssociative" t "_mathlib")
        if(ref(arg(arg(n,3),2),d,w)!=k || ref(arg(arg(n,4),2),d,w)!=k)reject("fold-instance")
    }else if(op[n]!="List.foldr")reject("fold-instance")
    return maximum(last(n,0),d)
}
function monoidFold(n,d,f,u,r,    m,t,w,i,k,a,b,g){
    m=op[f]=="HMul.hMul";t=m?"":"Add";w=t "CommMonoid"
    i=arg(f,4);requireOp(i,m?"instHMul":"instHAdd")
    k=monoid(arg(i,2),d+2,m,0)
    i=arg(n,4);requireOp(i,"inst" (r?"Left":"Right") "CommutativeOfCommutativeOfAssociative")
    g=arg(i,2);check(g,"lambda");g=arg(g,2);check(g,"lambda");g=arg(g,2)
    check(g,op[f]);requireOp(arg(g,4),m?"instHMul":"instHAdd")
    if(monoid(arg(arg(g,4),2),d+2,m,0)!=k ||
       token[arg(g,5)]!="v:1" || token[arg(g,6)]!="v:0")reject("fold-instance")
    a=arg(i,3);requireOp(a,t "CommMagma.to_isCommutative")
    a=arg(a,2);requireOp(a,t "CommSemigroup.to" t "CommMagma")
    a=arg(a,2);requireOp(a,w ".to" t "CommSemigroup")
    b=arg(i,4);requireOp(b,t "Semigroup.to_isAssociative")
    b=arg(b,2);requireOp(b,t "Monoid.to" t "Semigroup")
    b=arg(b,2);requireOp(b,w ".to" t "Monoid")
    if(ref(arg(a,2),d,w)!=k || ref(arg(b,2),d,w)!=k)reject("fold-instance")
    if(u!=(m?"@Z(1)":"@Z(0)"))reject("fold-unit")
    return bin(u,m?"*":"+",aggregate(last(n,0),d,m,"~"))
}
