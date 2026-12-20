#!/usr/bin/env bash
# Coverage accounting after a successful rocqchk run. A checker trace is
# never used to construct declarations or as evidence for a C++L law.
set -euo pipefail
export LC_ALL=C
decls=${1:?D1 environment}
log=${2:?rocqchk -o output}
grep -Fxq 'Modules were successfully checked' "$log"
grep -Fxq '* Theory: Set is predicative' "$log"
grep -Fxq '* Theory: Rewrite rules are not allowed' "$log"
for field in 'Axioms' 'Constants/Inductives relying on type-in-type' \
        'Constants/Inductives relying on unsafe (co)fixpoints' 'Inductives whose positivity is assumed'
do
    grep -Fxq "* $field: <none>" "$log"
done
awk -F '\t' '
    FILENAME==ARGV[1] {
        if(NF!=7 || $1!="D1" || $2!="rocq" || $4!~/^(opaque|definition|external)$/ ||
           $3!~/^(Stdlib|mathcomp)\./ || $3 in kind)exit 2
        kind[$3]=$4
        next
    }
    # Module signatures can occur more than once. Count each key once.
    sub(/^ *checking cst:/,"") && ($0 in kind) { seen[$0]=1 }
    END {
        for(name in kind){
            if(!(name in seen)){print "Missing checker entry",name;exit 2}
            n[kind[name]]++
        }
        if(!n["opaque"] || !n["definition"] || !n["external"])exit 2
        print "Rocq",n["opaque"],"opaque",n["definition"],"definitions",n["external"],"external"
    }' "$decls" "$log"
