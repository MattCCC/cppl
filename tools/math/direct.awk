# Stable, injective routing for concrete Lean scalars outside the native
# namespace partitions. Preserve the full D1 record and original proof edges.
function directScalar(name,ty,    a,dom) {
    if(name !~ /^(Nat|Int|Bool|Lean\.Grind|Lean\.Omega|Std\.Tactic\.BVDecide|Mathlib\.Tactic\.Ring)\.[A-Za-z0-9_.'@]+$/ ||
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
    if(name !~ /^Nested(Int|Nat)\.[A-Za-z0-9_.'@]+$/ ||
       origin !~ /^[A-Za-z0-9_.'@]+\.[A-Za-z0-9_.'@]+$/)return ""
    carrier=substr(name,7,3)
    if(name!="Nested" carrier "." origin ||
       ty !~ ("^[phs]:[^ ]+ c:" carrier " "))return ""
    return "Generic" carrier ".ext_" escapeScalar(origin)
}
function directStdlib(name,ty,    a,dom) {
    if(name !~ /^Stdlib\.[A-Za-z0-9_.]+$/ || name ~ /\.Private/ ||
       name ~ /^Stdlib\.(omega\.OmegaLemmas|NArith\.BinNat\.N|PArith\.BinPos\.Pos|Bool\.Bool|Arith\.PeanoNat\.Nat|ZArith\.Znat\.(Z2Nat|Zabs2Nat|Nat2Z)|ZArith\.BinInt\.Z)\.[a-zA-Z0-9_]+$/ ||
       ty !~ /^[phs]:[^ ]+ i:Corelib\./)return ""
    split(substr(ty,1,160),a," ")
    if(a[2]=="i:Corelib.Init.Datatypes.nat:0")dom="Nat"
    else if(a[2]=="i:Corelib.Numbers.BinNums.Z:0")dom="Z"
    else if(a[2]=="i:Corelib.Init.Datatypes.bool:0")dom="Bool"
    else return ""
    gsub(/_/,"_u",name)
    gsub(/\./,"_d",name)
    return dom ".ext_" name
}
{
    directID=$1=="D1" && $2=="lean"?directScalar($3,$5):""
    if($1=="D1" && $2=="lean" && $3~/^Nested(Int|Nat)\./)
        directID=nestedScalar($3,$5,$7)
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
        sub(/^Z\./,zn,$3)
        sub(/^Bool\./,rb,$3)
    }
}
