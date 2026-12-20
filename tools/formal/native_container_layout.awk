# Normalize the four record dumps used in the Rocq container proofs.
# In select mode retain just the original records for negative controls.
function fail() { bad = 1; exit 1 }
function field(name, type,    i) {
    if ($1 !~ /^[0-9]+$/ || $2 != "|" || $NF != name) fail()
    if (expected[++pos] != name) fail()
    if (type != "") {
        i = $0
        sub(/^ *[0-9]+ *[|] +/, "", i)
        if (i != type " " name) fail()
    }
    fields = fields "; " $1
}
BEGIN {
    ns = "cppl::kernel::"
    frame = "class " ns "FrameBuffer<struct " ns
    node = ns "detail::OrderedTable<unsigned int, __int128>::Node"
    key[frame "Type>"] = "binder"
    key[frame "(anonymous namespace)::Assumption>"] = "assumption"
    key[frame "Proposition>"] = "proposition"
    key["struct " node] = "linear_node"
}
/^ *0 [|] (class|struct) / {
    if (active) fail()
    header = $0
    sub(/^ *0 [|] /, "", header)
    if (!(header in key)) next
    active = key[header]
    if (++seen[active] != 1) fail()
    pos = 0
    fields = ""
    if (active == "linear_node") {
        count = split("row first second left right parent height", expected, " ")
    } else {
        count = split("data_ size_ capacity_", expected, " ")
        data = substr(header, length("class cppl::kernel::FrameBuffer<") + 1)
        sub(/>$/, " *", data)
    }
}
active {
    if (select) print
    if (active == "linear_node") {
        if ($NF == "row") field("row", "struct std::pair<const unsigned int, __int128>")
        if ($NF == "first") field("first", "const unsigned int")
        if ($NF == "second") field("second", "__int128")
        if ($NF == "left" || $NF == "right") field($NF, "class std::unique_ptr<struct " node ">")
        if ($NF == "parent") field("parent", "Node *")
        if ($NF == "height") field("height", "int")
    } else {
        if ($NF == "data_") field("data_", data)
        if ($NF == "size_" || $NF == "capacity_") field($NF, "std::size_t")
    }
    if ($0 ~ /\[sizeof=/) {
        if (pos != count || $0 !~ /\[sizeof=[0-9]+, dsize=[0-9]+, align=[0-9]+,/) fail()
        size = align = $0
        sub(/^.*\[sizeof=/, "", size)
        sub(/,.*/, "", size)
        sub(/^.* align=/, "", align)
        sub(/,.*/, "", align)
        line[active] = "Definition " active "_fields : list Z := [" size "; " align fields "]."
        active = ""
    }
}
END {
    if (bad || active) exit 1
    for (header in key) if (seen[key[header]] != 1) exit 1
    if (select) exit 0
    print "(* Clang 22 record layouts from check.cpp and linear.cpp. *)"
    print "From Stdlib Require Import List ZArith."
    print "Import ListNotations."
    print "Local Open Scope Z_scope."
    print ""
    print "(* sizeof, alignment, data, size, capacity *)"
    print line["binder"]
    print line["assumption"]
    print line["proposition"]
    print ""
    print "(* sizeof, alignment, row, key, coefficient, left, right, parent, height *)"
    print line["linear_node"]
}
