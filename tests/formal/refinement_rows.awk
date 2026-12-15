# Reads the snapshot writers (compiler/driver/src/refinement_snapshot_*.cpp) and
# states in C++, for each record: its C++ type and tag, the sort of every value
# written, and that the values name every member of the type.
function finish(    s, n, i, c, depth, part, field, types, name, names, member, members, seen, accessors) {
    s = text
    sub(/^[^(]*\(/, "", s); sub(/\);[[:space:]]*$/, "", s)
    for (i = 1; i <= length(s); i++) {
        c = substr(s, i, 1)
        if (c == "(") depth++
        if (c == ")") depth--
        if (c == "," && depth == 0) { field[++n] = part; part = "" } else part = part c
    }
    field[++n] = part
    for (i = 1; i <= n; i++) gsub(/^[[:space:]]+|[[:space:]]+$/, "", field[i])
    tags = tags "template <> struct Tag<" type "> { static constexpr std::string_view value = " field[1] "; };\n"
    for (i = 2; i <= n; i++) {
        types = types (i > 2 ? ", " : "") "decltype((" field[i] "))"
        name = field[i]
        gsub(/^\(\*|\)$/, "", name); sub(/^x\./, "", name)
        member = name; sub(/[.(].*$/, "", member)
        if (member "()" == name || member "(" == name) accessors = 1
        if (!(member in seen)) { seen[member] = 1; members = members (members == "" ? "" : ", ") "m_" member }
        gsub(/[()]/, "", name); sub(/\.has_value$/, "", name); gsub(/\./, "_", name)
        names = names (i > 2 ? ", " : "") "\"" name "\""
    }
    rows = rows "    print(" field[1] ", {" names "}, +[]([[maybe_unused]] const " type "& x) {\n"
    # A type read through accessors shows no members to count.
    if (members == "") rows = rows "        static_assert(std::is_empty_v<" type ">);\n"
    else if (!accessors) rows = rows "        [[maybe_unused]] const auto& [" members "] = x;\n"
    rows = rows "        return Row<" types ">();\n    });\n"
}
/^void Writer::write\(const / { type = $0; sub(/^void Writer::write\(const /, "", type); sub(/&.*$/, "", type); next }
/^    record\(/ { text = ""; open = 1 }
open { text = text " " $0; if ($0 ~ /;[[:space:]]*$/) { open = 0; finish() } }
END {
    if (open || tags == "") exit 1
    printf "%s\nvoid rows() {\n%s}\n", tags, rows
}
