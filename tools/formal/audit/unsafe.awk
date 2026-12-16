# awk -f unsafe.awk FILE.v...
#
# Sentences that leave a proof open or turn a check of Rocq's kernel off,
# outside comments and strings. Print Assumptions finds what a theorem rests
# on; this finds such a sentence whether or not a listed theorem reaches it.
BEGIN {
    open_sentence = "^((Local|Global|Polymorphic|Monomorphic|Program) +)*(Admitted|Axioms?|Parameters?|Conjecture|Declare +ML +Module|Extract +Constant|Extraction +Implicit|Primitive)( |\\.|$)"
    switched = "(Unset +(Guard|Positivity|Universe) +Checking|Set +(Type +In +Type|Rewriting +Rules|Definitional +UIP)|bypass_check|Rewrite +Rules?)"
}
FNR == 1 {
    if (depth || quoted) { print "unterminated comment or string before " FILENAME; found = 1 }
    depth = 0; quoted = 0; fresh = 1; sentence = ""
}
{
    text = $0
    while (text != "") {
        if (quoted) {
            i = index(text, "\"")
            if (!i) break
            quoted = 0
            text = substr(text, i + 1)
            continue
        }
        if (!match(text, /\(\*|\*\)|"/)) { if (!depth) code(text); break }
        token = substr(text, RSTART, RLENGTH)
        head = substr(text, 1, RSTART - 1)
        text = substr(text, RSTART + RLENGTH)
        if (!depth) code(head)
        if (token == "\"") quoted = 1
        else if (token == "(*") depth++
        else if (depth) depth--
    }
    if (!depth && !quoted) code(" ")
}
function code(part,    i, rest) {
    while (match(part, /\.( |$)/)) {
        judge(sentence substr(part, 1, RSTART))
        sentence = ""
        part = substr(part, RSTART + 1)
    }
    sentence = sentence part
    if (length(sentence) > 4000) sentence = substr(sentence, 1, 2000)
}
function judge(s) {
    gsub(/[ \t]+/, " ", s)
    sub(/^[ {}*+-]*/, "", s)
    if (s ~ open_sentence || s ~ switched || s ~ /(^|[ ;[(])(admit|give_up)([ ;.)\]]|$)/) { print FILENAME ":" FNR ": " substr(s, 1, 120); found = 1 }
}
END { exit !found }
