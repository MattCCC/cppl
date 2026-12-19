# Input is llvm-objdump -dr --line-numbers restricted to Builder::subtract.
# Emit only literal bytes. The Rocq decoder supplies instruction semantics.
function refuse(reason) {
    print "native wide: " reason > "/dev/stderr"
    error = 1
    exit 1
}

function address(s,    i, n, h) {
    sub(/:$/, "", s)
    if (s !~ /^[0-9a-f]+$/ || length(s) > 16) refuse("invalid address")
    n = 0
    for (i = 1; i <= length(s); ++i) {
        h = index("0123456789abcdef", substr(s, i, 1)) - 1
        n = n * 16 + h
        if (n > 4294967295) refuse("unexpected section size")
    }
    return n
}

BEGIN {
    name[1] = "coefficient_code"
    name[2] = "constant_code"
    # After the table copy, up to and including the root test and JE.
    name[3] = "copy_code"
    start[3] = 44
    size[3] = 45
    expected[1] = expected[2] = 7
    expected[3] = 8
    start[1] = 117
    start[2] = 212
    size[1] = 30
    size[2] = 34
    branch[1] = 847
    branch[2] = 854
}
/file format elf64-x86-64$/ { elf++ }
$2 == "<" symbol ">:" {
    if (++found != 1) refuse("duplicate subtract definition")
    base = address($1)
    next
}
/^; .*\/kernel\/src\/linear\.cpp:[0-9]+$/ {
    split($0, part, ":")
    line = part[2] + 0
    if (line == 49 && ++copies > 2) refuse("extra subtraction")
    next
}
/^;/ { line = 0; next }
$1 ~ /^[0-9a-f]+:$/ && found {
    off = address($1) - base
    for (site = 1; site <= 3; ++site) {
        if (off < start[site] || off >= start[site] + size[site]) continue
        if (off != start[site] + count[site]) refuse("gap, duplicate or relocation")
        ++rows[site]
        if (site <= 2 && (copies != site || line != (rows[site] == 7 ? branch[site] : 49)))
            refuse("unexpected inline location")
        row = ""
        for (i = 2; i <= NF && $i ~ /^[0-9a-f][0-9a-f]$/; ++i) {
            row = row (i == 2 ? "" : "; ") "0x" $i
            count[site]++
        }
        if (row == "") refuse("missing instruction bytes")
        data[site] = data[site] (rows[site] == 1 ? "" : ";\n    ") row
    }
}
END {
    if (error) exit 1
    if (elf != 1 || found != 1 || copies != 2) refuse("expected two inlined subtractions in one ELF64 object")
    print "(* Clang 22, kernel/src/linear.cpp. Checked by tools/formal/verify_native_wide.sh. *)"
    print "From Stdlib Require Import List ZArith."
    print "Import ListNotations."
    print "Local Open Scope Z_scope."
    for (site = 1; site <= 3; ++site) {
        if (count[site] != size[site] || rows[site] != expected[site]) refuse("incomplete block")
        print "\nDefinition " name[site] " : list Z :="
        print "  [ " data[site] " ]."
    }
}
