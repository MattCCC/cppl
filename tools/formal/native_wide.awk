# Input is llvm-objdump -dr --line-numbers for Builder::subtract and OrderedTable::clone.
# Emit literal bytes and their offsets in the symbol. The Rocq decoder supplies instruction semantics.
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
    # Offsets from the beginning of Builder::subtract in the text section.
    name[1] = "coefficient_code"
    start[1] = 117
    size[1] = 30
    expected[1] = 7
    branch[1] = 867
    name[2] = "constant_code"
    start[2] = 212
    size[2] = 34
    expected[2] = 7
    branch[2] = 874
    name[3] = "copy_code"
    start[3] = 44
    size[3] = 45
    expected[3] = 8
    name[4] = "result_code"
    start[4] = 388
    size[4] = 19
    expected[4] = 5
    name[5] = "epilogue_code"
    start[5] = 407
    size[5] = 35
    expected[5] = 10
    name[6] = "entry_code"
    start[6] = 0
    size[6] = 44
    expected[6] = 13
    name[7] = "clone_entry"
    start[7] = 0
    size[7] = 46
    expected[7] = 13
    name[8] = "clone_empty"
    start[8] = 352
    size[8] = 40
    expected[8] = 12
    name[9] = "left_descent_code"
    start[9] = 89
    size[9] = 28
    expected[9] = 9
    name[10] = "advance_code"
    start[10] = 147
    size[10] = 65
    expected[10] = 23
    name[11] = "constant_diagnostic"
    start[11] = 246
    size[11] = 20
    expected[11] = 4
    name[12] = "coefficient_diagnostic"
    start[12] = 442
    size[12] = 20
    expected[12] = 4
    sites = 12
    insert_target = "_ZN4cppl6kernel6detail12OrderedTableIjnSt4lessIjEE6insertIRKjJEEESt4pairIPNS5_4NodeEbERSt10unique_ptrISA_St14default_deleteISA_EESB_OT_DpOT0_-0x4"
    remove_target = "_ZN4cppl6kernel6detail12OrderedTableIjnSt4lessIjEE6removeERSt10unique_ptrINS5_4NodeESt14default_deleteIS7_EERKj-0x4"
}
/file format elf64-x86-64$/ { elf++ }
$2 == "<" symbol ">:" {
    if (++found != 1) refuse("duplicate subtract definition")
    base = address($1)
    in_clone = 0
    next
}
$2 == "<" clone ">:" {
    if (++clones != 1) refuse("duplicate table clone")
    base = address($1)
    in_clone = 1
    next
}
/^; .*\/kernel\/src\/linear\.cpp:[0-9]+$/ {
    split($0, part, ":")
    line = part[2] + 0
    if (!in_clone && line == 49 && ++copies > 2) refuse("extra subtraction")
    next
}
/^;/ { line = 0; next }
$1 ~ /^[0-9a-f]+:$/ && (found || clones) {
    off = address($1) - base
    if (!in_clone && (off == 262 || off == 458) && $2 == "R_X86_64_PLT32") {
        if (++requests[off] != 1 || NF != 3 || $3 != "_Znwm-0x4")
            refuse("wrong diagnostic allocation relocation")
        next
    }
    if (!in_clone && off == 40 && $2 == "R_X86_64_PLT32") {
        if (++calls != 1 || $3 != clone "-0x4") refuse("wrong clone relocation")
        next
    }
    if (!in_clone && off == 113 && $2 == "R_X86_64_PLT32") {
        if (++inserts != 1 || $3 != insert_target) refuse("wrong insert relocation")
        next
    }
    if (!in_clone && off == 159 && $2 == "R_X86_64_PLT32") {
        if (++removals != 1 || $3 != remove_target) refuse("wrong remove relocation")
        next
    }
    for (site = 1; site <= sites; ++site) {
        if ((site == 7 || site == 8) != in_clone) continue
        if (off < start[site] || off >= start[site] + size[site]) continue
        if (off != start[site] + count[site]) refuse("gap, duplicate or relocation")
        if (!rows[site]) entry[site] = off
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
    if (clones != 1 || calls != 1) refuse("missing clone or relocation")
    if (inserts != 1 || removals != 1) refuse("missing table operation relocation")
    if (requests[262] != 1 || requests[458] != 1) refuse("missing diagnostic allocation relocation")
    if (tree != "" && tree != 1 && tree != 2) refuse("unknown output selection")
    print "(* Clang 22, kernel/src/linear.cpp. Checked by tools/formal/verify_native_wide.sh. *)"
    print "From Stdlib Require Import List ZArith."
    print "Import ListNotations."
    print "Local Open Scope Z_scope."
    for (site = 1; site <= sites; ++site) {
        if (count[site] != size[site] || rows[site] != expected[site]) refuse("incomplete block")
        if (site <= 8 ? tree != "" : (site <= 10 ? tree != 1 : tree != 2)) continue
        print "\nDefinition " name[site] " : list Z :="
        print "  [ " data[site] " ]."
    }
    if (tree == 2) {
        print "\nDefinition diagnostic_ranges : list (Z * list Z) :="
        print "  [ (" entry[11] ", constant_diagnostic); (" entry[12] ", coefficient_diagnostic) ]."
        exit 0
    }
    if (tree == 1) {
        print "\nDefinition traversal_ranges : list (Z * list Z) :="
        print "  [ (" entry[9] ", left_descent_code); (" entry[10] ", advance_code) ]."
        exit 0
    }
    print "\nDefinition code_ranges : list (Z * list Z) :="
    for (site = 1; site <= 6; ++site)
        print (site == 1 ? "  [ " : "    ") "(" entry[site] ", " name[site] ")" (site == 6 ? " ]." : ";")
    print "\nDefinition clone_ranges : list (Z * list Z) :="
    print "  [ (" entry[7] ", clone_entry); (" entry[8] ", clone_empty) ]."
}
