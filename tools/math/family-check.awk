# Record accounting is independent of the family decoder.
function stop(why){ print why,FILENAME,FNR > "/dev/stderr"; invalid=1; exit 2 }
FILENAME==ARGV[1]{
    prefix=family=="dictionary"?"Option.std_":"List." family "_"
    if(NF!=7 || $1!="D1" || $2!="lean" || index(directID,prefix)!=1 ||
       ($3 in ids) || (directID in keys))stop("invalid family record")
    ids[$3]=directID;keys[directID]=$3
    next
}
FILENAME==ARGV[2]{
    if(NF!=2 || !($2 in ids) || ids[$2]!=$1 || taken[$2]++)stop("invalid origin")
    ready[$1]=1;next
}
FILENAME==ARGV[3]{
    if(NF!=3 || !($1 in ids) || taken[$1]++ ||
       $2!~/^[a-zA-Z0-9._-]+$/ || $3!~/^[a-zA-Z0-9._-]+$/)stop("invalid failure")
    print ids[$1],$2 "-" $3 > err
    next
}
{
    name=$2;sub(/\./,"_",name)
    if(NF!=3 || $1!="lean" || !($2 in ready) ||
       index($3,"law math_" name "(")!=1 || $3!~/ proves \(.*\);$/ ||
       length($3)>2048 || $3~/[;].|[[:cntrl:]#\\]|\/[\/*]/)stop("invalid candidate")
    delete ready[$2]
    print
}
END{
    if(!invalid && (length(ready) || length(taken)!=length(ids)))stop("incomplete family")
}
