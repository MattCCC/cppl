# usage: awk -f refinement_schema.awk WRITTEN CompilationSnapshotSchema.v
# WRITTEN is the output of refinement_schema.cpp. Refuses any record whose
# sorts or field names the Rocq model states differently, in either direction.
function refuse(what) { print what > "/dev/stderr"; bad = 1 }
function compact(s) { gsub(/[[:space:]]+/, " ", s); gsub(/^ | $/, "", s); return s }
# The alternatives of a choice in the order sort() gives them.
function choice(list,    tag, n, i, j, t, out) {
    gsub(/[";\[\]]/, " ", list); n = split(compact(list), tag, " ")
    for (i = 2; i <= n; i++) for (j = i; j > 1 && tag[j] < tag[j-1]; j--) { t = tag[j]; tag[j] = tag[j-1]; tag[j-1] = t }
    for (i = 1; i <= n; i++) out = out " " tag[i]
    return out
}
function model_row(text,    tag, body, name) {
    if (!match(text, /^ *\| "[A-Za-z0-9]+" => Some \[/)) return
    tag = text; sub(/^ *\| "/, "", tag); sub(/".*$/, "", tag)
    body = substr(text, RLENGTH + 1); sub(/\] *$/, "", body)
    for (name in choices) gsub("SChoice " name "\\)", "SChoice" choices[name] ")", body)
    body = compact(body); gsub(/; /, ";", body); modelled[tag] = body; models++
}
NR == FNR && $1 == "version" { version = $2; next }
NR == FNR {
    sorts = ""; names = ""
    n = split($0, cell, "\t")
    for (i = 2; i <= n; i++) {
        split(cell[i], part, " ")
        names = names (i > 2 ? ";" : "") part[1]
        sorts = sorts (i > 2 ? ";" : "") substr(cell[i], length(part[1]) + 2)
    }
    written[cell[1]] = sorts; written_names[cell[1]] = names; writes++
    next
}
/^Definition [A-Za-z]+_tags : list string := \[/ { list = $2; text = ""; sub(/^.*:= /, "") }
list != "" { text = text " " $0; if (/\]\.$/) { sub(/\.$/, "", text); choices[list] = choice(text); list = "" } ; next }
/^  match tag with/ { rows = 1; text = ""; next }
rows && (/^  \| /) { model_row(text); text = "" }
rows && /end\.$/ { rows = 0 }
rows { text = text " " $0; next }
/^Definition wire_version : N := / && $NF != version "%N." { refuse("wire version " version " written, modelled as " $NF) }
/^Module [A-Za-z0-9]+\.$/ { record = $2; sub(/\.$/, "", record); count[record] = 0; next }
/^Definition [a-z_]+ : nat := [0-9]+\.$/ {
    if ($6 != count[record] ".") refuse(record ": field " $2 " is not at position " count[record])
    name = $2; sub(/^f_/, "", name)
    fields[record] = fields[record] (count[record]++ ? ";" : "") name
}
END {
    if (writes < 200 || models < 200) refuse("schema not read: " writes " written, " models " modelled records")
    for (tag in written) {
        if (!(tag in modelled)) refuse(tag ": written, not modelled")
        else if (modelled[tag] != written[tag]) refuse(tag ": written as " written[tag] "; modelled as " modelled[tag])
        if ((tag in fields) && fields[tag] != written_names[tag])
            refuse(tag ": written fields " written_names[tag] "; modelled fields " fields[tag])
    }
    # These three are not written from one C++ type; every capture carries them.
    for (tag in modelled)
        if (!(tag in written) && tag !~ /^(Compilation|Coefficient|StringPair)$/) refuse(tag ": modelled, not written")
    if (bad) exit 1
    print writes " written records have the modelled schema"
}
