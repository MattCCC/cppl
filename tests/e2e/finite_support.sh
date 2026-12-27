#!/usr/bin/env bash
# SPEC: CXXTYPE-015 INDUCT-005 EXISTS-004
set -euo pipefail
cppl=$1
recheck=$5
mkdir -p "$3"
cd "$(mktemp -d "$3/support.XXXXXXXX")"

cat > outside.cpp <<'CPP'
law outside(@Set<@Z> s)
    proves (exists (@Z x) { !contains(s, x) });

law missing(@Map<@Z, int> m)
    proves (exists (@Z k) { !m.contains(k) });
CPP

cat > bounded.cpp <<'CPP'
law set_bounded(@Set<@N> a)
    proves (exists (@N b) { forall (@N x) { contains(a, x) ==> x <= b } });
law map_bounded(@Map<@N, int> m)
    proves (exists (@N b) { forall (@N k) { m.contains(k) ==> k < b } });
law signed_bounded(@Set<@Z> s)
    proves (exists (@N b) { forall (@Z x) { s.contains(x) ==> x < @Z(b) } });
CPP

# Finiteness provides neither a particular absent key nor an inhabitant.
# A finite key domain may itself be covered.
cat > invalid.cpp <<'CPP'
law fixed(@Set<@Z> s) proves (!s.contains(0));
law present(@Map<@Z, int> m) proves (exists (@Z k) { m.contains(k) });
law inhabited(@Set<@Z> s) proves (exists (@Z x) { s.contains(x) });
law finite(@Set<bool> s) proves (exists (bool x) { !s.contains(x) });
law capped(@Set<@N> s) proves (forall (@N x) { s.contains(x) ==> x <= @N(10) });
law unguarded(@Set<@N> s) proves (exists (@N b) { forall (@N x) { x <= b } });
law maximum(@Map<@N, int> m)
    proves (exists (@N b) { m.contains(b) && forall (@N x) { m.contains(x) ==> x <= b } });
CPP

for std in c++17 c++20 c++23 c++26; do
    "$cppl" -std="$std" -fsyntax-only outside.cpp --cppl-emit-evidence=outside.ev
    "$recheck" outside.ev > checked
    grep -Fq '2 proven assumption-free, 0 proven relative to trusted premises, 0 trusted, 0 rejected of 2 obligations' checked
    "$cppl" -std="$std" -fsyntax-only bounded.cpp --cppl-emit-evidence=bounded.ev
    "$recheck" bounded.ev > checked
    grep -Fq '3 proven assumption-free, 0 proven relative to trusted premises, 0 trusted, 0 rejected of 3 obligations' checked
    cp outside.ev stale.ev
    if "$cppl" -std="$std" -fsyntax-only invalid.cpp --cppl-emit-evidence=stale.ev > error 2>&1 || test -s stale.ev; then
        exit 1
    fi
    for name in fixed present inhabited finite capped unguarded maximum; do
        grep -Fq "law '$name' is not proven" error || { cat error >&2; exit 1; }
    done
done

# Keep the statement intact but subtract one from the newly observed
# entry instead of taking its successor in the induction step.
sed 's/(exists_intro (int 0 s) (prim add_wrap/(exists_intro (int 0 s) (prim sub_wrap/' \
    outside.ev > changed.ev
if cmp -s outside.ev changed.ev || "$recheck" changed.ev > rejected 2>&1; then
    exit 1
fi
grep -Fq '2 rejected' rejected || { cat rejected >&2; exit 1; }
