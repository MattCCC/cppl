# Read the scheduler's data as text. Never execute Make recipes.
function edge(m,d) {
    if (view=="deps") links[m]=links[m] " " d
    else links[d]=links[d] " " m
}
function snapshot(    file,i,n,m,line,path,copy,rc) {
    file=build "/.rocq-build.mk"
    while ((getline line <file)>0) {
        if (line !~ /^module_[A-Za-z0-9_]+:/) continue
        sub(/:/,"",line)
        sub(/^module_/,"",line)
        gsub(/ module_/," ",line)
        n=split(line,a," ")
        m=a[1]
        if (known[m]++) return 0
        for(i=2;i<=n;i++) edge(m,a[i])
    }
    close(file)
    if (!(target in known)) return 0
    for(i=1;i<ARGC;i++) {
        path=ARGV[i]
        m=path
        sub(/^.*\//,"",m)
        if (!(substr(m,1,length(m)-2) in known)) return 0
        copy=build "/" m
        while ((rc=getline line <path)>0)
            if ((getline other <copy)!=1 || ("x" line)!=("x" other)) return 0
        if (rc<0 || (getline other <copy)!=0) return 0
        close(copy)
        close(path)
    }
    return 1
}
BEGIN {
    if (snapshot()) {
        print "Scheduler snapshot: " build "/.rocq-build.mk"
        exit
    }
    for(m in links) delete links[m]
    print "Approximate source imports only (missing or outdated snapshot, generated modules excluded)"
}
FNR==1 {
    module=FILENAME
    sub(/^.*\//,"",module)
    sub(/\.v$/,"",module)
    reading=0
}
/^[[:space:]]*From[[:space:]]+CppL[[:space:]]+Require[[:space:]]/ {
    sub(/^.*Require[[:space:]]+(Import|Export)?[[:space:]]*/,"")
    reading=1
}
reading {
    if (sub(/\..*$/,"")) reading=0
    for (i=1;i<=NF;i++) if ($i ~ /^[A-Za-z][A-Za-z0-9_]*$/) edge(module,$i)
}
END {
    queue[1]=target
    seen[target]=1
    last=1
    for(i=1;i<=last;i++) {
        n=split(links[queue[i]],neighbors," ")
        for(j=1;j<=n;j++) {
            d=neighbors[j]
            if (!seen[d]++) {
                print d
                if(view=="impact") queue[++last]=d
            }
        }
    }
}
