# awk -f compare.awk -v suite=S -v trace=T -v areas=A primitives.tsv reference
#
# Holds a trace of the compiled probes against the reference, state by state,
# and the accounting against both. Prints one summary line for every probe.
# Every disagreement is an error; the first twenty are printed.
function fail(text) {
    if (++errors <= 20) print "semantic mismatch: " text > "/dev/stderr"
}
function entry_of(probe,    i) {
    if (probe in exact) return exact[probe]
    for (i = 1; i <= families; i++)
        if (index(probe, family[i]) == 1) return family_entry[i]
    return 0
}
function class_of(outcome) {
    sub(/:.*/, "", outcome)
    return outcome
}
BEGIN {
    FS = OFS = "\t"
    read = getline traced < trace
    if (read != 1 || traced != "# semantic-trace 1") { print "no semantic trace: " trace > "/dev/stderr"; fatal = 1; exit 1 }
}
FNR == NR {
    if ($0 ~ /^#/) next
    if (NF != 7 || $3 == "" || $4 == "") { fail("malformed accounting row: " $0); next }
    if ($1 " " $2 in stated) fail("accounted twice: " $2)
    stated[$1 " " $2] = 1
    if ($6 !~ /^(exact|unspecified|conservative|refused|defect|unmodeled)$/ || $7 !~ /^(detected|silent|-)$/) fail("unknown accounting value: " $0)
    if (!index(" " areas " ", " " $3 " ")) fail("unknown area: " $3)
    witnessed[$3] = 1
    if ($1 != suite) next
    entry++
    name[entry] = $2; classes[entry] = $5; formal[entry] = $6; ub[entry] = $7
    if ($2 ~ /\*$/) { family[++families] = substr($2, 1, length($2) - 1); family_entry[families] = entry }
    else exact[$2] = entry
    next
}
FNR == 1 {
    if ($1 != "# semantic-reference 1" || $2 != "suite=" suite) { print "no semantic reference for " suite > "/dev/stderr"; fatal = 1; exit 1 }
    next
}
{
    key = $1 OFS $2 OFS $3 OFS $4 OFS $5
    if ((getline traced < trace) != 1) { fail("the trace ends before " key); exit 1 }
    if (substr(traced, 1, length(key) + 1) != key OFS) { fail("the trace has another state than " key); exit 1 }
    observed = substr(traced, length(key) + 2)
    states++
    if (!($2 in known)) { known[$2] = entry_of($2); if (!known[$2]) fail("not accounted for: " $2) }
    e = known[$2]
    rows[e]++
    permitted = split($6, alternative, "|")
    runs = split(observed, outcome, ";")
    free = 0
    split("", allowed)
    for (i = 1; i <= permitted; i++) {
        allowed[alternative[i]] = 1
        seen[e, class_of(alternative[i])] = 1
        if (alternative[i] == "undefined") free = 1
    }
    if ($1 != "S" && permitted - free > 1) choice[e] = 1
    if ($1 == "S") {
        if (runs < 2 && permitted > 1) idle[e " " $2] = 1
        else swept[e " " $2] = 1
        refusals[e] += runs - 1
    } else if (runs != 1) fail("outcomes of refused allocations outside a sweep: " key)
    if (free) {
        undefined_states[e]++
        if (observed == "undefined") caught[e]++
        next
    }
    for (i = 1; i <= runs; i++)
        if (!(outcome[i] in allowed)) { fail(key " did " outcome[i] (i > 1 ? " with allocation " (i - 1) " refused" : "") ", not " $6); break }
}
END {
    if (fatal) exit 1
    if ((getline traced < trace) > 0) fail("the trace has further states: " traced)
    if (states == 0) fail("no state was compared")
    split("value raise undefined terminate", order, " ")
    for (i = 1; i <= entry; i++) {
        if (!rows[i]) { fail("accounted for but never run: " name[i]); continue }
        found = ""
        for (j = 1; j <= 4; j++) if ((i, order[j]) in seen) found = found (found == "" ? "" : ",") order[j]
        if (found != classes[i]) fail(name[i] " has the outcomes " found ", stated are " classes[i])
        expected = !undefined_states[i] ? "-" : caught[i] == undefined_states[i] ? "detected" : "silent"
        if (formal[i] == "unspecified" && !(i in choice)) fail(name[i] " has no unspecified choice, stated is one")
        if (ub[i] != expected) fail(name[i] " undefined behaviour is " expected ", stated is " ub[i])
        printf "native\t%s\tstates=%d\tundefined=%d\tcaught=%d\trefused-allocations=%d\n", name[i], rows[i], undefined_states[i], caught[i], refusals[i]
    }
    for (probe in idle) if (!(probe in swept)) fail("a sweep that never refused an allocation: " probe)
    split(areas, required, " ")
    for (i in required) if (!(required[i] in witnessed)) fail("no probe witnesses " required[i])
    if (errors) { print errors " semantic mismatches" > "/dev/stderr"; exit 1 }
}
