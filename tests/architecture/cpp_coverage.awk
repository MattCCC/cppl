# The last column of each implemented row names one or more CTest checks.
# The Linux release profile also exercises each foreign boundary.
BEGIN {
    FS = "[|]"
    n = split(selected, checks, ",")
    for (i = 1; i <= n; ++i) registered[checks[i]] = 1
    split("C++98/03 C++11 C++14 C++17 C++20 C++23 C++26", modes, " ")
}
/^# / {
    sub(/\r$/, "")
    table = 0
    if ($0 == "# C++ integration status") table = 1
    if ($0 == "# C++ standard compatibility") table = 2
    if ($0 == "# FFI status") table = 3
}
table == 2 && /^\|/ {
    mode = $2
    gsub(/^[[:space:]]+|[[:space:]]+$/, "", mode)
    if (mode == "C++ mode" || mode ~ /^-+$/) next
    if (++mode_rows[mode] > 1 || $3 !~ /^[[:space:]]*`IMPLEMENTED`[[:space:]]*$/ ||
        $5 !~ /`conformance_standard_modes`/) {
        print "expected a unique implemented and tested C++ mode: " mode
        failed = 1
    }
}
table && /^\|/ && $3 ~ /IMPLEMENTED/ {
    sub(/[[:space:]]+$/, "", $2)
    if (table == 3 && seen[$2]++) {
        print "duplicate FFI boundary" $2
        failed = 1
    }
    ++rows[table]
    if ($5 ~ /^[[:space:]]*$/) {
        print "missing cpp_integration test for" $2
        failed = 1
        next
    }
    n = split($5, names, ",")
    for (i = 1; i <= n; ++i) {
        name = names[i]
        sub(/^[[:space:]]*`/, "", name)
        sub(/`[[:space:]]*$/, "", name)
        if (!(name in registered)) {
            print "unknown or unselected cpp_integration test for" $2 ": " name
            failed = 1
        }
    }
}
END {
    for (i in modes) {
        if (!(modes[i] in mode_rows)) {
            print "missing C++ mode: " modes[i]
            failed = 1
        }
    }
    if (!rows[1] || !rows[2]) {
        print "expected implemented rows in both C++ status tables"
        failed = 1
    }
    if (rows[3] < 11) {
        print "expected all 11 implemented FFI boundaries"
        failed = 1
    }
    exit failed
}
