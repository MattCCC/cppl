#!/usr/bin/env bash
# SCHEMA-067. Run under tests/support/bounded.sh with absolute tool paths.
# Arguments: compiler, rechecker, scratch root, optional GNU time.
set -euo pipefail
cppl=$1
recheck=$2
timer=${4:-/usr/bin/time}
mkdir -p "$3"
cd "$(mktemp -d "$3/uses.XXXXXXXX")"
printf 'uses\tdependency\tbuild_s\tbuild_KiB\treplay_s\treplay_KiB\tbytes\tdirect\trefs\n'
for n in 1 100 1000; do
    mkdir "cache$n"
    for order in xy yx; do
        awk -v n="$n" -v order="$order" 'BEGIN {
            goal=(order=="xy" ? "f(x)==f(y)" : "f(y)==f(x)")
            sig="(@Type T,@Fn<T,T> f,T x,T y) expects(x==y) proves(" goal ")"
            print "law earlier" sig ";"
            for(i=1;i<=n;++i) print "law reuse" i sig " { exact earlier(f,x,y); }"
        }' > claims.cpp
        "$timer" -o construct -f '%e\t%M' "$cppl" -std=c++20 -fsyntax-only claims.cpp \
            "--cppl-proof-cache=cache$n" --cppl-emit-evidence=claims.ev
        "$timer" -o replay -f '%e\t%M' "$recheck" claims.ev > report
        grep -Fq "$((n+1)) proven assumption-free, 0 proven relative to trusted premises, 0 trusted, 0 rejected" report
        if grep -q '^[(]typed_law ' claims.ev; then
            direct=$(grep -c '(direct 0)' claims.ev)
            refs=$(grep -c '(forall_elim ' claims.ev)
            test "$direct" = 1
            test "$refs" = "$n"
            sed -n '1s/^PROVEN obligation typed:\([0-9a-f]*\):.*/\1/p' report > "$order.id"
            test "$(wc -c < "$order.id")" = 65
            test "$(grep -c "(forall_elim 0 (d$(cat "$order.id") " claims.ev)" = "$n"
            if [[ "$order" == yx ]] && cmp -s xy.id yx.id; then exit 1; fi
        else
            # Legacy evidence embeds each application proof tree.
            direct=$(grep -c '^(obligation ' claims.ev)
            refs=0
        fi
        printf '%s\t%s\t%s\t%s\t%s\t%s\t%s\n' "$n" "$order" "$(cat construct)" "$(cat replay)" \
            "$(wc -c < claims.ev)" "$direct" "$refs"
    done
done
