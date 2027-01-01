# awk -f specification.awk -v roots=FILE MODULE.glob...
#
# The definitions the meaning of the root names rests on, from Rocq's own
# cross references: every name a root's statement mentions, every name those
# definitions mention, and so on. A theorem contributes its statement and not
# its proof. Names outside the development are Rocq's library. Prints
# qualified names, sorted by the caller.
function finish_source(    path) {
    path = FILENAME
    sub(/\.glob$/, ".v", path)
    source = ""
    while ((getline line < path) > 0) source = source line "\n"
    close(path)
}
function qualified(lib, section, name) {
    sub(/^CppL\./, "", lib)
    return lib "." (section == "<>" ? "" : section ".") name
}
function depends(name, target) {
    if (!((name, target) in edge)) {
        edge[name, target] = 1
        uses[name] = uses[name] " " target
    }
}
BEGIN { while ((getline line < roots) > 0) root[line] = 1 }
FNR == 1 { finish_source(); owner = ""; limit = 0; last_def = 0 }
/^DIGEST / { next }
/^F/ { library = substr($1, 2); next }
/^R/ {
    split(substr($1, 2), at, ":")
    if (owner == "" || $2 !~ /^CppL\./ || (limit && at[1] + 0 > limit)) next
    if ($5 ~ /^(def|ind|rec|constr|proj|thm|prfax|class|inst|abbrev|not|scheme|coe)$/)
        depends(owner, qualified($2, $3, $4))
    next
}
$1 ~ /^(def|ind|rec|prf|prfax|class|inst|abbrev|coe|scheme|ex|thm)$/ {
    split($2, at, ":")
    name = qualified(library, $3, $4)
    # Rocq emits all heads of a mutual fixpoint before the references
    # of any body. The recursive calls themselves are local bindings.
    if ($1 == "def" && owner != "" && last_def == FNR - 1) {
        depends(owner, name)
        depends(name, owner)
    }
    if ($1 == "def") last_def = FNR
    owner = name
    kind[owner] = $1
    limit = 0
    if ($1 == "prf" || $1 == "thm") {
        offset = index(substr(source, at[1] + 1), "Proof")
        if (offset) limit = at[1] + offset
    }
    next
}
# A constructor and a projection are part of the type they are declared in.
$1 ~ /^(constr|proj)$/ { parent[qualified(library, $3, $4)] = owner }
END {
    for (name in root) {
        if (!(name in kind)) { print "no such name: " name > "/dev/stderr"; exit 1 }
        queue[++last] = name
        seen[name] = 1
    }
    for (first = 1; first <= last; first++) {
        name = queue[first]
        if (!(name in root) && kind[name] !~ /^(prf|thm|scheme|ex|abbrev)$/) print name
        count = split(uses[name], next_name, " ")
        for (i = 1; i <= count; i++) {
            target = next_name[i]
            if (target in parent) target = parent[target]
            if (!(target in kind) || target in seen) continue
            seen[target] = 1
            queue[++last] = target
        }
    }
}
