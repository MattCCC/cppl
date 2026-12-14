# Split canonical ReplayDocument frames into the exact context and ordered
# proof-bearing rows. User bytes are hex atoms; constructor markers cannot
# occur inside strings. The typed checker, not this framing tool, validates
# the meanings. Preserve byte identity, even when two verdicts are equal.
function fail() { bad=1; exit 2 }
function balanced(s,    i,c,depth) {
    depth=0
    for(i=1;i<=length(s);i++) {
        c=substr(s,i,1)
        if(c=="(") depth++
        else if(c==")") { depth--; if(depth<0) return 0 }
    }
    return depth==0
}
{
    if ($0 !~ /^\(ReplayDocument / || $0 !~ /\)\)$/ || $0 ~ /[^ -~]/) fail()
    marker=" (ReplayObligation "
    first=index($0,marker)
    # Capture never writes an empty batch.
    if (!first) fail()
    context=substr($0,1,first-1)
    if (context !~ /\) \(L$/ || !balanced(context "))")) fail()
    if (context != previous) { print "C " context; previous=context }
    rest=substr($0,first+1,length($0)-first-2)
    while (length(rest)) {
        at=index(rest,marker)
        if (at) { row=substr(rest,1,at-1); rest=substr(rest,at+1) }
        else { row=rest; rest="" }
        if (row !~ /^\(ReplayObligation / || row !~ /\)$/ || !balanced(row)) fail()
        print "O " row; n++
    }
}
END { if (bad || n+0 != expected+0) exit 2 }
