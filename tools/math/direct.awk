# Stable, injective routing for concrete Lean scalars outside the native
# namespace partitions. Preserve the full D1 record and original proof edges.
function directScalar(name,ty,    a,dom) {
    if(name !~ /^(Nat|Int|Bool|Lean\.Grind|Lean\.Omega|Std\.Tactic\.BVDecide|Mathlib\.Tactic\.Ring)\.[A-Za-z0-9_.'@]+$/ ||
       name ~ /^(Nat|Int|Bool)\.[a-zA-Z0-9_]+$/ ||
       ty !~ /^[phs]:[^ ]+ c:(Nat|Int|Bool) /)return ""
    split(substr(ty,1,160),a," ")
    if(a[2]!~/^c:(Nat|Int|Bool)$/)return ""
    dom=a[2]=="c:Int"?"Z":substr(a[2],3)
    gsub(/_/,"_u",name)
    gsub(/\./,"_d",name)
    gsub(/'/,"_p",name)
    gsub(/@/,"_a",name)
    return dom ".ext_" name
}
{
    directID=$1=="D1" && $2=="lean"?directScalar($3,$5):""
    if(dispatch){
        if(directID!="")print $0 >> "lean.ir"
        else print "lean",$3,"namespace" >> "other"
    }
}
