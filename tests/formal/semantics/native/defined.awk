# Generate keys for a second, uninstrumented binary or check its trace.
# No outcome, even an observed trap, can change the reference partition.
function fail(message) {
    print "defined states: " message > "/dev/stderr"
    failed = 1
    exit 1
}
BEGIN {
    FS = OFS = "\t"
    if (trace != "" && ((getline line < trace) != 1 || line != "# semantic-trace 1"))
        fail("missing trace header")
}
NR == 1 {
    if ($1 != "# semantic-reference 1" || $2 != "suite=" suite) fail("wrong reference")
    next
}
{
    if (NF != 6 || $1 !~ /^(H|F|S)$/ || $2 == "" || $6 == "" ||
        $3 !~ /^-?[0-9]+$/ || $4 !~ /^-?[0-9]+$/ || $5 !~ /^-?[0-9]+$/) fail("bad row " NR)
    key = $1 OFS $2 OFS $3 OFS $4 OFS $5
    count = split($6, choices, /[|]/)
    split("", allowed)
    for (i = 1; i <= count; i++) {
        if (choices[i] !~ /^(undefined|terminate|value:-?[0-9]+|raise:(allocation|substitution|box|variant|other))$/)
            fail("bad alternative for " key)
        allowed[choices[i]] = 1
    }
    if ("undefined" in allowed) {
        excluded++
        next
    }
    states++
    if (trace == "") { print key; next }
    if ((getline line < trace) != 1 || substr(line, 1, length(key) + 1) != key OFS)
        fail("expected " key)
    n = split(substr(line, length(key) + 2), results, /;/)
    if (!n || ($1 != "S" && n != 1)) fail("bad result count for " key)
    if ($1 == "S" && count > 1 && n == 1) idle[$2] = 1
    if (n > 1) swept[$2] = 1
    for (i = 1; i <= n; i++)
        if (!(results[i] in allowed)) fail("unexpected result for " key ": " results[i])
    refusals += n - 1
}
END {
    if (failed) exit 1
    if (!states) fail("empty defined domain")
    if (trace != "") {
        if ((getline line < trace) != 0) fail("extra or unreadable trace")
        for (probe in idle) if (!(probe in swept)) fail("no allocation refused for " probe)
        printf "plain\t%s\tstates=%d\tub-possible=%d\trefused-allocations=%d\n", suite, states, excluded, refusals
    }
}
