# Cross-check the section boundaries in SPEC.md with the actual test
# registrations. A rule mentioned only in a fixture, an editor test or a
# document needs a regression in the suite that exercises the rule.
function record(path,   line, result, id) {
    if (path in seen) return
    seen[path] = 1
    while ((result = (getline line < path)) > 0) {
        while (match(line, /[A-Z][A-Z0-9_]*-[0-9][0-9][0-9]/)) {
            id = substr(line, RSTART, RLENGTH)
            line = substr(line, RSTART + RLENGTH)
            if (line !~ /^[A-Za-z0-9_]/ && id in core) covered[id] = 1
        }
    }
    close(path)
    if (result < 0) {
        print "unreadable registered test " path > "/dev/stderr"
        bad = 1
    }
}
NR == FNR {
    if ($0 ~ /^```/) { fenced = !fenced; next }
    if (fenced) next
    if (/^# 5\. /) { active = 1; start++; next }
    if (/^# 25\. /) { active = 0; finish++; next }
    if (active && match($0, /^([-*] )?\[[A-Z][A-Z0-9_]*-[0-9][0-9][0-9]\]/)) {
        id = substr($0, 1, RLENGTH - 1)
        sub(/^.*\[/, "", id)
        core[id] = 1
    }
    next
}
{
    sub(/#.*/, "")
    if (/^cppl_add_script_test\(/) registration = "script"
    if (/^cppl_add_unit_test\(/) registration = "unit"
    if (!registration) next
    for (i = 1; i <= NF; ++i) {
        path = $i
        sub(/\)$/, "", path)
        if ((registration == "script" && path ~ /^(negative|e2e|conformance)\/[a-zA-Z0-9_]+\.sh$/) ||
            (registration == "unit" && path ~ /^(unit|kernel)\/[a-zA-Z0-9_]+\.cpp$/))
            record("tests/" path)
    }
    if (/\)/) registration = ""
}
END {
    for (id in core) {
        count++
        if (!(id in covered)) {
            print "no registered regression cites core rule " id > "/dev/stderr"
            bad = 1
        }
    }
    if (start != 1 || finish != 1 || active || !count || bad) exit 1
    print count " rules in SPEC sections 5 through 24 have registered regression citations"
}
