# M5 observation ledger. The chronological native record is independent of
# the batch split. Output the expected flattened verdict sequence; skipped
# obligations are accounted for but never submitted as proof evidence.
# This file does not decide any logical judgment.
function emit(status, rest) { print status rest }
{
    phase = (n < all ? "NATIVE" : n < all + standalone ? "WRITTEN" : "AUXILIARY")
    if ($1 != phase || $3 != sprintf("%d", n)) { bad = 1; next }
    prefix = phase " " $2 " " sprintf("%d", n)
    if (substr($0,1,length(prefix)) != prefix) { bad = 1; next }
    rest = substr($0,length(prefix)+1)
    # A skipped obligation has no wire verdict to compare. Parse its
    # single nonempty identity as strictly as the emitted verdicts.
    name = substr(rest, 2)
    if (rest != "" && substr(rest, 1, 1) != " ") bad = 1
    if ($2 == "SKIPPED") {
        if (phase != "NATIVE" || name == "\"\"" || !quoted_names(name, 1)) bad = 1
        no_candidate++
    } else if ($2 == "TRUSTED") {
        if (phase != "NATIVE" || !quoted_names(name, 1)) bad = 1
        t++; emit($2, rest)
    } else if ($2 == "PROVEN" || $2 == "REJECTED" || $2 == "RELATIVE") {
        if ($2 == "RELATIVE") {
            if (phase == "AUXILIARY" || !quoted_names(name, 0)) bad = 1
        } else if (rest != "") bad = 1
        if (phase == "NATIVE") c++
        else if (phase == "WRITTEN") w++
        else a++
        emit($2, rest)
    } else bad = 1
    n++
}
END {
    if (bad || n != all + standalone + auxiliary || c+0 != candidates ||
        t+0 != trusted || no_candidate+0 != skipped || w+0 != standalone || a+0 != auxiliary) exit 2
}
