# Validate the shape, completion marker, ordering and exit classification of
# the extracted checker's report before any of it reaches the caller.
# Logical soundness is checked by Rocq, not by this transport validator.
# Quoted names use OCaml %S; build replay also compares them byte for byte.
function quoted_names(s, one,    i,j,c,n,closed,digits,nonempty) {
    i = 1; n = 0
    while (i <= length(s)) {
        if (substr(s,i,1) != "\"") return 0
        i++; closed = 0; nonempty = 0
        while (i <= length(s)) {
            c = substr(s,i++,1)
            if (c == "\"") { closed = 1; break }
            nonempty = 1
            if (c == "\\") {
                if (i > length(s)) return 0
                c = substr(s,i++,1)
                if (c ~ /^[0-9]$/) {
                    digits = c substr(s,i,2)
                    if (digits !~ /^[0-9][0-9][0-9]$/ || digits+0 > 255) return 0
                    i += 2
                } else if (c != "\\" && c != "\"" && c !~ /^[nrtb]$/) return 0
            } else if (c !~ /^[ -~]$/) return 0
        }
        if (!closed || (!one && !nonempty)) return 0
        n++
        if (i <= length(s)) {
            if (substr(s,i++,1) != " " || i > length(s)) return 0
        }
    }
    return one ? n == 1 : n >= 1
}
BEGIN { n = 0; rejected = 0; complete = 0; refused = 0; bad = 0; wire_lines = 0; report_lines = 0; expected = 0 }
# The emitter's vocabulary contains only fixed constructor names, decimal
# integers and hex byte strings. Thus a ReplayObligation token cannot be
# smuggled in via a user string. Count claims in the canonical wire document,
# not in the checker's self-reported COMPLETE marker. The typed parser still
# validates the full syntax and meanings; this is only transport accounting.
FILENAME == ARGV[1] {
    wire_lines++
    if (!bound) {
        if (FNR != 1 || $0 !~ /^\(ReplayDocument / || $0 !~ /\)\)$/) bad = 1
        expected += gsub(/\(ReplayObligation /, "", $0)
    } else if (FNR == 1) {
        if ($0 !~ /^\(ReplayInventoryDocument \(ReplayDocument / || $0 !~ /\)\)$/) bad = 1
        inventory_count = gsub(/\(ReplayObligation /, "", $0)
    } else if (FNR == 2) {
        if ($0 !~ /^\(ReplayDocument / || $0 !~ /\)\)$/) bad = 1
        expected = gsub(/\(ReplayObligation /, "", $0)
    } else if (FNR != 3 || $0 != ")") bad = 1
    next
}
{
    report_lines++
    if (complete || refused) { bad = 1; next }
    if ($0 == "REFUSED") {
        if (FNR != 1 || status != 1) bad = 1
        refused = 1
        next
    }
    if ($0 == "COMPLETE " sprintf("%d", n)) {
        complete = 1
        next
    }
    if ($0 == "PROVEN " sprintf("%d", n)) { n++; next }
    if ($0 == "REJECTED " sprintf("%d", n)) { rejected = 1; n++; next }
    if ($1 == "RELATIVE" || $1 == "TRUSTED") {
        prefix = $1 " " sprintf("%d", n) " "
        if (index($0,prefix) == 1 && quoted_names(substr($0,length(prefix)+1), $1 == "TRUSTED")) {
            n++; next
        }
    }
    bad = 1
}
END {
    if (bad || (!bound && wire_lines != 1) ||
        (bound && (wire_lines != 3 || inventory_count != expected)) ||
        (refused && report_lines != 1) || (!refused && (!complete || n != expected)) ||
        (!refused && ((status == 0 && rejected) || (status == 1 && !rejected))) ||
        (bound && !refused && status != 0)) exit 2
}
