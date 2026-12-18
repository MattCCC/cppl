# Scheduler TSVs are already sorted by descending elapsed seconds.
BEGIN {FS="\t"}
NR==1 {
    commands=($0=="seconds\tmodule\tcommand")
    if (!commands && $0!="seconds\tstatus\tmodule") exit 1
    if (mode!="cache") print
    next
}
{
    module=commands ? $2 : $3
    if (NF<3 || $1 !~ /^[0-9]+([.][0-9]*)?$/ || module !~ /^[A-Za-z][A-Za-z0-9_]*$/) exit 1
    if (!commands && $2 !~ /^(compiled|local|shared|failed)$/) exit 1
    if (name!="" && module!=name) next
    count[$2]++
    rows++
    if (mode!="cache" && rows<=limit) print
}
END {
    if (!rows) {
        print "No recorded timing rows for this query" > "/dev/stderr"
        exit 1
    }
    if (mode=="cache")
        printf "visited=%d compiled=%d local=%d shared=%d failed=%d\n",rows,count["compiled"],count["local"],count["shared"],count["failed"]
}
