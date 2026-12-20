# Loaded before decode.awk only in a scratch survey. Assign a unique local
# routing name. Preserve the real declaration and its original module in
# origins. No synthesized D1 records are written to the import library.
{
    split(substr($5,1,160),surveyTokens," ")
    domainKey=surveyTokens[2]
    origin=$3
    if($2=="lean" && domainKey~/^c:(Bool|Nat|Int)$/)
        route=substr(domainKey,3) "."
    else if($2=="rocq" && domainKey==nat)route=nn
    else if($2=="rocq" && domainKey==ztype)route=zn
    else if($2=="rocq" && domainKey==booltype)route=rb
    else exit 2
    shortDomain=domainKey==nat || domainKey=="c:Nat"?"Nat":\
        (domainKey==ztype || domainKey=="c:Int"?"Z":"Bool")
    suffix=sprintf("survey_%09d",NR)
    print shortDomain "." suffix "\t" $2 "\t" origin "\t" $4 "\t" route suffix > "origins"
    $3=route suffix
}
