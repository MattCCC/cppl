# Quoted names use OCaml %S; build replay also compares them byte for byte.
function quoted_names(s, one,    i,c,n,closed,digits,nonempty) {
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
