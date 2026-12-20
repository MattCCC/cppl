# Stable, injective routing for concrete Lean scalars outside the native
# namespace partitions. Preserve the full D1 record and original proof edges.
BEGIN {
    for (byte=1;byte<256;byte++)escapeByte[sprintf("%c",byte)]=sprintf("_%02x",byte)
}
# LC_ALL=C makes each non-alphanumeric byte an unambiguous ASCII escape.
function collectionName(name,    dot,key,i,c){
    if(name!~/^Array\./ && (name!~/^(Function|Option|List|Fin|BitVec|Finset|Set)\./ || name~/^[A-Za-z0-9]+\.[A-Za-z0-9_]+$/))return ""
    dot=index(name,".")
    key=name~/^Array\./?"List.array_":substr(name,1,dot) "qualified_"
    for(i=dot+1;i<=length(name);i++){
        c=substr(name,i,1)
        if(!(c in escapeByte))exit 2
        key=key (c~/^[a-zA-Z0-9]$/?c:escapeByte[c])
    }
    return key
}
function familyName(name,   prefix,key,i,c){
    if(name~/^Std\.(Ext)?(Tree|Hash)(Map|Set)\./)prefix="Option.std_"
    else if(name~/^Vector\./)prefix="List.vector_"
    else if(name~/^Multiset\./)prefix="List.multiset_"
    else return ""
    key=prefix
    for(i=index(name,".")+1;i<=length(name);i++){
        c=substr(name,i,1)
        if(!(c in escapeByte))exit 2
        key=key (c~/^[a-zA-Z0-9]$/?c:escapeByte[c])
    }
    return key
}
function rocqList(name){
    if(sub(/^Stdlib\.Lists\.List\./,"",name))return "List.rocq_std_" name
    if(sub(/^mathcomp\.boot\.seq\./,"",name))return "List.rocq_mc_" name
    return ""
}
function directScalar(name,ty,    a,dom) {
    if(name !~ /^(Nat|Int|Bool|Lean\.Grind|Lean\.Omega|Std\.Tactic\.BVDecide|Mathlib\.Tactic\.Ring|Odd|Even|IsCoprime|Prime|Dvd\.dvd|Pell|Tactic\.NormNum)\.[A-Za-z0-9_.'@]+$/ ||
       name ~ /^(Nat|Int|Bool)\.[a-zA-Z0-9_]+$/ ||
       ty !~ /^[phs]:[^ ]+ c:(Nat|Int|Bool) /)return ""
    split(substr(ty,1,160),a," ")
    if(a[2]!~/^c:(Nat|Int|Bool)$/)return ""
    dom=a[2]=="c:Int"?"Z":substr(a[2],3)
    return dom ".ext_" escapeScalar(name)
}
function escapeScalar(name) {
    gsub(/_/,"_u",name)
    gsub(/\./,"_d",name)
    gsub(/'/,"_p",name)
    gsub(/@/,"_a",name)
    return name
}
function nestedScalar(name,ty,origin,    carrier) {
    if(name !~ /^Nested(Int|Nat|Bool|Set)\.[A-Za-z0-9_.'@]+$/ ||
       origin !~ /^[A-Za-z0-9_.'@]+\.[A-Za-z0-9_.'@]+$/)return ""
    carrier=substr(name,7,index(name,".")-7)
    if(name!="Nested" carrier "." origin)return ""
    if(carrier=="Set"){
        if(ty !~ /^[phs]:[^ ]+ a:1 c:Set@\[0\] c:Int /)return ""
    }else if(ty !~ ("^[phs]:[^ ]+ c:" carrier " "))return ""
    return "Generic" carrier ".ext_" escapeScalar(origin)
}
function directStdlib(name,ty,    a,dom) {
    if(name !~ /^Stdlib\.[A-Za-z0-9_.]+$/ || name ~ /\.Private/ ||
       name ~ /^Stdlib\.(omega\.OmegaLemmas|NArith\.BinNat\.N|PArith\.BinPos\.Pos|Bool\.Bool|Arith\.PeanoNat\.Nat|ZArith\.Znat\.(Z2Nat|Zabs2Nat|Nat2Z)|ZArith\.BinInt\.Z)\.[a-zA-Z0-9_]+$/ ||
       ty !~ /^[phs]:[^ ]+ i:Corelib\./)return ""
    split(substr(ty,1,160),a," ")
    if(a[2]=="i:Corelib.Init.Datatypes.nat:0")dom="Nat"
    else if(a[2]=="i:Corelib.Numbers.BinNums.Z:0")dom="Z"
    else if(a[2]=="i:Corelib.Numbers.BinNums.N:0")dom="BN"
    else if(a[2]=="i:Corelib.Numbers.BinNums.positive:0")dom="Pos"
    else if(a[2]=="i:Corelib.Init.Datatypes.bool:0")dom="Bool"
    else return ""
    gsub(/_/,"_u",name)
    gsub(/\./,"_d",name)
    return dom ".ext_" name
}
{
    directID=$1=="D1" && $2=="lean"?directScalar($3,$5):""
    if($1=="D1" && $2=="lean" && ($3~/^Std\.(Ext)?(Tree|Hash)(Map|Set)\./ ||
       (externalFamily && $3~/^(Vector|Multiset)\./)))
        directID=familyName($3)
    if($1=="D1" && $2=="lean" && $3~/^(Function|Option|Array|List|Fin|BitVec|Finset|Set)\./){
        directID=collectionName($3)
        if(routeCollections && directID!="")$3=directID
    }
    if($1=="D1" && $2=="lean" && $3~/^Nested(Int|Nat|Bool|Set)\./)
        directID=nestedScalar($3,$5,$7)
    if($1=="D1" && $2=="lean" && $3~/^NestedNat\.Array\./){
        if(directID!~/^GenericNat\.ext_Array_d/ || $3!="NestedNat." $7)exit 2
        directID=collectionName($7)
        sub(/^List\.array_/,"List.array_nat_",directID)
        if(routeCollections)$3=directID
    }
    if($1=="D1" && $2=="lean" && $3~/^NestedNat\.List\./){
        if(directID!~/^GenericNat\.ext_List_d/ || $3!="NestedNat." $7)exit 2
        directID="List.natural_" escapeScalar(substr($7,6))
        if(routeCollections)$3=directID
    }
    if($1=="D1" && $2=="lean" && $3~/^(Exposed|Rewritten)(Int|Nat|Bool)\.[A-Za-z0-9_.'@]+$/){
        viewName=substr($3,1,index($3,".")-1)
        exposedType=viewName
        sub(/^(Exposed|Rewritten)/,"",exposedType)
        if($3==viewName "." $7 && $5~("^[phs]:[^ ]+ c:" exposedType " "))
            directID="Generic" exposedType (viewName~/^Exposed/?".unfold_":".rewrite_") escapeScalar($7)
    }
    if($1=="D1" && $2=="lean" && $3~/^LogicBool\.[A-Za-z0-9_.'@]+$/ &&
       $3=="LogicBool." $7 && $5~/^p:a c:Bool p:b c:Bool /)
        directID="GenericBool.logic_" escapeScalar($7)
    # The set decoder expects the local suffix as its origin. Only provide
    # that view after checking the real qualified name and Set Int carrier.
    if(routeSet && $3~/^NestedSet\./){
        if(directID!~/^GenericSet\.ext_/)exit 2
        $3=directID
        $7=substr(directID,length("GenericSet.")+1)
    }
    if($1=="D1" && $2=="rocq")directID=directStdlib($3,$5)
    if(dispatch){
        originSource=$2=="lean"?"lean":"stdlib"
        if(directID!="")print $0 >> (originSource ".ir")
        else print originSource,$3,"namespace" >> "other"
    }
    # Only the in-memory decoder view uses a scalar namespace prefix.
    if(routeStdlib && $2=="rocq" && directID!=""){
        $3=directID
        sub(/^Nat\./,nn,$3)
        sub(/^BN\./,bn,$3)
        sub(/^Pos\./,pn,$3)
        sub(/^Z\./,zn,$3)
        sub(/^Bool\./,rb,$3)
    }
}
