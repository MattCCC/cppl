#!/usr/bin/env bash
# Synthetic D1 terms. Exercise instance, argument, binder and accounting checks.
set -euo pipefail
export LC_ALL=C
here=$(cd "$(dirname "$0")/.." && pwd)
awk 'BEGIN {
    OFS="\t"
    m="c:Std.HashMap@[u%2C%20v] "
    head="h:A u:u+1 h:B u:v+1 h:eq a:1 c:BEq@[u] v:1 h:hash a:1 c:Hashable@[u+1] v:2 h:m a:4 " m "v:3 v:2 v:1 v:0 "
    ty=head "p:x v:4 p:y v:4 a:3 c:Eq@[v+1] v:5 "
    lookup="a:7 c:Std.HashMap.getD@[u%2C%20v] v:6 v:5 v:4 v:3 v:2 v:1 v:0"
    tree=ty lookup " v:0"
    print "D1","lean","Std.HashMap.read_first","Test",tree,"-","-"
    altered=tree;sub("c:Hashable","c:BEq",altered)
    print "D1","lean","Std.HashMap.badHash","Test",altered,"-","-"
    altered=tree;sub("v:2 v:1 v:0 v:0$","v:2 v:0 v:1 v:0",altered)
    print "D1","lean","Std.HashMap.wrongSlot","Test",altered,"-","-"
    altered=tree;sub("getD@","getKeyD@",altered)
    print "D1","lean","Std.HashMap.wrongOperation","Test",altered,"-","-"
    altered=tree;sub("getD@\\[u%2C%20v\\]","getD@[v%2C%20u]",altered)
    print "D1","lean","Std.HashMap.wrongUniverse","Test",altered,"-","-"
    print "D1","lean","Std.HashMap.trailing","Test",tree " v:1","-","-"
}' > sample.ir
bash "$here/family.sh" dictionary sample.ir first > selected
[[ $(wc -l < selected) -eq 1 && $(wc -l < first/rejected.tsv) -eq 5 ]]
grep -Fq 'math_Option_std_HashMap_2eread_5ffirst(@Map<@Z,@Z> m5, @Z k6, @Z v7) proves (((contains(m5, k6) ? at(m5, k6) : v7) == v7));' selected
LC_ALL=C sort -r sample.ir > reversed.ir
bash "$here/family.sh" dictionary reversed.ir second | cmp - selected
reject() {
    if awk -F '\t' -v family=dictionary -v err=discard -f "$here/direct.awk" -f "$here/family-check.awk" \
        sample.ir "$1" "$2" "$3" > invalid.out 2> invalid.log; then
        echo 'unaccounted family result accepted' >&2
        exit 1
    fi
}
sed 's/read_first/badHash/' first/origins.tsv > wrong
cat selected selected > duplicate
sed 's/read_5ffirst/read_5fsecond/g' selected > other
reject wrong first/rejected.tsv selected
reject first/origins.tsv first/rejected.tsv duplicate
reject first/origins.tsv first/rejected.tsv other
reject first/origins.tsv /dev/null selected
reject first/origins.tsv first/rejected.tsv /dev/null
