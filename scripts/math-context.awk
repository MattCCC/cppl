# Bounded lookup only. The batch validator checks every declaration separately.
function emit(id,group,body,   key) {
    if (replay!="" && group !~ /^(stdlib|mathcomp|lean)$/) {
        published[id]=1
        return
    }
    if (id in published) return
    if (detail) {
        if (id==topic) {print group, id; print body; hits++}
        return
    }
    if (topic=="") {
        if (!(group in count)) order[++groups]=group
        count[group]++
    } else {
        key=tolower(group " " id " " body)
        if (!index(key,tolower(topic))) return
        if (++hits>offset && hits<=offset+12) print group, id
    }
    total++
}
BEGIN {FS="\t"}
/^law math_/ {
    split($0,fields,/[ (]/)
    group=FILENAME
    sub(/^.*\//,"",group)
    body=$0
    while (body !~ /;$/) {
        if ((getline line)<=0 || line !~ /^    (expects|proves) /) exit 2
        body=body "\n" line
    }
    emit(fields[2],group,body)
    next
}
replay!="" && FILENAME==replay "/review" {
    if (NF!=3 || $3 !~ /^law math_/) exit 2
    split($3,fields,/[ (]/)
    emit(fields[2],$1,$3)
}
END {
    if (detail) {
        if (hits!=1) {print "Expected one exact math_ identifier" > "/dev/stderr"; exit 2}
    } else {
        for (i=1;i<=groups;i++) print order[i],count[order[i]]
        print total+0,(replay!=""?"candidate names outside library":"laws")
        if (hits>offset+12) print "Next page --offset",offset+12
    }
}
