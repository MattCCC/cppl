# awk -f relations.awk relations.tsv report
#
# Every theorem of the audit that takes a refinement or a simulation as a
# premise is conditional on it. The relation has to be recorded, and where it
# is recorded as discharged the named theorem has to conclude it, resting only
# on relations that are themselves discharged and never on itself.
function fail(text) { print "premise audit: " text > "/dev/stderr"; errors++ }
function bare(name) { sub(/^@/, "", name); sub(/^.*\./, "", name); return name }
function refining(name) {
    # The native recursions also state their induction hypotheses at a
    # particular size, builder level, platform or certificate. performs says
    # of a program of the machine that it does what the evaluator computes.
    return name ~ /(refines|refine|refinement|simulation|corresponds|correspondence|contract)(_at)?$/ ||
           name ~ /^(value_at_level|check_under_at|check_at|impl_promise|norm_promise|subst_promise|performs)$/
}
# The relations a discharge depends on, depth first; a cycle is circular.
function walk(relation, path,    count, i, premise) {
    if (state[relation] == 2) return
    if (state[relation] == 1) { fail("circular refinement assumption: " path " -> " relation); return }
    state[relation] = 1
    count = split(needs[theorem[relation]], premise, " ")
    for (i = 1; i <= count; i++) {
        if (status[premise[i]] != "discharged") { if (status[relation] == "discharged") fail(relation " is discharged by " theorem[relation] " only under " premise[i]) }
        else walk(premise[i], path " -> " relation)
    }
    state[relation] = 2
}
FNR == NR {
    FS = "\t"; $0 = $0
    if ($0 ~ /^#/) next
    if (NF != 4 || $2 !~ /^(discharged|open|parameter)$/ || $4 == "" || ($2 == "open") != ($3 == "-")) { fail("malformed relation: " $0); next }
    if ($1 in status) fail("recorded twice: " $1)
    status[$1] = $2; theorem[$1] = $3; why[$1] = $4
    next
}
FNR == 1 { FS = " "; $0 = $0 }
{ gsub(/"/, "") }
$1 == "premise" && refining(bare($3)) {
    r = bare($3)
    if (($2, r) in taken) next
    taken[$2, r] = 1
    if (r in status && status[r] == "parameter" && index($2, theorem[r] ".") != 1) fail($2 " assumes " r ", which only " theorem[r] " may")
    conditional[r]++
    example[r] = example[r] == "" ? $2 : example[r]
    needs[$2] = needs[$2] " " r
}
$1 == "conclusion" { concluded[$2, bare($3)] = 1; concludes[$2] = concludes[$2] (concludes[$2] ? " and " : "") bare($3); theorems++ }
END {
    if (theorems == 0) fail("no theorem was read")
    for (r in conditional) if (!(r in status)) fail(conditional[r] " theorems assume " r ", which is not recorded, such as " example[r])
    for (r in status) {
        if (!(r in conditional)) fail("recorded but assumed by no theorem: " r)
        if (status[r] == "discharged") {
            if (!(theorem[r] in concludes)) fail(theorem[r] " is not audited")
            else if (!((theorem[r], r) in concluded)) fail(theorem[r] " concludes " concludes[theorem[r]] ", not " r)
        }
    }
    for (r in status) if (status[r] == "discharged") walk(r, "")
    for (r in status) printf "%s\t%s\t%d theorems\t%s\t%s\n", status[r], r, conditional[r], theorem[r], why[r]
    if (errors) exit 1
}
