# Cross-check dependencies of the selected first-order fragment. Upstream
# proof edges are provenance only. Each C++L proof starts from its own goal.
BEGIN { FS="\t" }
function fail(reason) { print reason, $3 > "/dev/stderr"; invalid=1; exit 1 }
function visit(key,    n,i,refs,dep) {
    if (state[key]==1) fail("cycle")
    if (state[key]==2) return
    state[key]=1
    n=split(proof[key],refs,",")
    for (i=1;i<=n;i++) {
        dep=lang[key] "." refs[i]
        if (dep in proof) visit(dep)
    }
    state[key]=2
    print key
}
{
    if (NF!=7 || $1!="D1" || length($0)>65536 || !$7) fail("malformed record")
    key=$2 "." $3
    if (key in proof) fail("duplicate declaration")
    keys[NR]=key
    proof[key]=$7
    lang[key]=$2
    # A pure proposition over variables may reference no constants at all.
    if (!$6) fail("missing dependency field")
    n=($6=="-" ? 0 : split($6,refs,","))
    for (i=1;i<=n;i++) {
        if ($2=="lean" && index(refs[i],"_private.Specialize.")==1)
            fail("temporary simplifier dependency")
        if (listed[refs[i]]==NR) fail("duplicate reference")
        listed[refs[i]]=NR
    }
    m=split($5,tree," ")
    for (i=1;i<=m;i++) {
        if (tree[i]!~/^[cik]:/) continue
        target=substr(tree[i],3)
        if (tree[i]~/^k:/) sub(/:[0-9]+$/,"",target)
        if ($2=="lean") sub(/@\[.*$/,"",target)
        if (listed[target]!=NR) fail("missing dependency")
        used[target]=NR
    }
    for (i=1;i<=n;i++) if (used[refs[i]]!=NR) fail("extra dependency")
}
END {
    if (invalid || !NR) exit 1
    for (j=1;j<=NR;j++) visit(keys[j])
}
