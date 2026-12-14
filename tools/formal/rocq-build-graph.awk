# Convert the .vo rules emitted by coqdep into an explicit phony Make DAG.
# A missing, extra local, duplicate or cyclic dependency is an error, not a
# Make warning that can be ignored. Only the project's flat CppL namespace is
# supported; coqdep does not list precompiled standard-library dependencies.
function fail(s) { print "Coq dependency graph: " s > "/dev/stderr"; bad=1; exit 1 }
function clean(s) { sub(/^\.\//,"",s); return s }
function visit(m,    a,n,i,d) {
    if (state[m]==1) fail("cycle at " m)
    if (state[m]==2) return
    state[m]=1
    n=split(deps[m],a," ")
    for(i=1;i<=n;i++) if(a[i]!="") visit(a[i])
    state[m]=2
}
FNR==NR {
    if ($0 !~ /^[A-Za-z][A-Za-z0-9_]*$/ || ($0 in known)) fail("invalid or duplicate module " $0)
    known[$0]=1; names[++count]=$0; next
}
{
    # coqdep emits ordinary .vo and quick .vos rules; only the former matter.
    m=clean($1)
    if(m !~ /\.vo$/) next
    sub(/\.vo$/,"",m)
    if (!(m in known)) fail("unexpected .vo target " m)
    if (seen[m]++) fail("duplicate .vo rule " m)
    line=$0
    if (sub(/^[^:]*:[ \t]*/,"",line)!=1) fail("missing colon for " m)
    n=split(line,words,/[ \t]+/)
    if (clean(words[1]) != m ".v") fail("missing source for " m)
    for(i=2;i<=n;i++) {
        d=clean(words[i]); if(d=="") continue
        # Rocq 9.3 lists its worker executable on ordinary .vo rules.
        # Only the toolchain path validated by the driver is exempt.
        if (d == ENVIRON["CPPL_ROCQ_GRAPH_WORKER"] || d == ENVIRON["CPPL_ROCQ_GRAPH_WORKER_RAW"]) continue
        if (d !~ /\.vo$/) fail("unsupported dependency " d " for " m)
        sub(/\.vo$/,"",d)
        if (!(d in known)) fail("untracked dependency " d " for " m)
        if (!edge[m,d]++) deps[m]=deps[m] (deps[m]=="" ? "" : " ") d
    }
}
END {
    if(bad) exit 1
    if(!count) fail("empty module set")
    for(i=1;i<=count;i++) if(!seen[names[i]]) fail("missing .vo rule for " names[i])
    for(i=1;i<=count;i++) visit(names[i])
    printf ".PHONY: all"
    for(i=1;i<=count;i++) printf " module_%s",names[i]
    printf "\nall:"
    for(i=1;i<=count;i++) printf " module_%s",names[i]
    printf "\n"
    for(i=1;i<=count;i++) {
        m=names[i]; printf "module_%s:",m
        n=split(deps[m],a," "); for(j=1;j<=n;j++) if(a[j]!="") printf " module_%s",a[j]
        printf "\n\t@bash \"$$CPPL_COQ_BUILD_WORKER\" %s",m
        for(j=1;j<=n;j++) if(a[j]!="") printf " %s",a[j]
        printf "\n"
    }
}
