# Input is the decoder's fully parenthesized prefix IR, never upstream
# source. Keep direct operators for existing nonzero-premise declarations
# whose definedness is checked together with the rest of the law.
BEGIN {
    while ((status=getline name < manifest)>0)
        if (name!~/^(Nat|Z)\.[a-zA-Z0-9_]+$/ || direct[name]++)exit 2
    if(status<0 || !length(direct) || close(manifest)!=0)exit 2
}
{
    id=$1
    sub(/:$/,"",id)
    if(/\((Nat\.(div|modulo)|Z\.(quot|rem)) /){
        if(id in direct){
            if(index($0,"(_ : ")==0)exit 2
        }else{
            gsub(/\(Nat\.div /,"(Nat.tdiv ")
            gsub(/\(Nat\.modulo /,"(Nat.tmod ")
            gsub(/\(Z\.quot /,"(Z.tdiv ")
            gsub(/\(Z\.rem /,"(Z.tmod ")
        }
    }
    print
}
