#!/usr/bin/env bash
# Reconcile pinned input identities and native checker diagnostics.
# This is a consistency check only. Run upstream-audit.sh for verification.
set -euo pipefail
export LC_ALL=C
here=$(cd "$(dirname "$0")" && pwd)
cd "${1:?native audit directory}"
awk '$2~/^math-(public|boot|rocq)\.ir$/{print;n++} END{if(n!=3)exit 2}' \
    "$here/environments.sha256" | sha256sum -c -
grep -Fxq 'Rocq 10436 opaque 7099 definitions 50 external' rocq.log
grep -Fxq 'Replayed 279034 public theorems' lean.log
grep '^axiom ' lean.log | sort | cmp - <(printf '%s\n' 'axiom Classical.choice' 'axiom Quot.sound' 'axiom propext')
if grep -Eq 'PANIC|uncaught exception|error:|error code:|no such file or directory' lean.log rocq.log; then exit 2; fi
awk '
    /^Checked [1-9][0-9]* theorem roots$/ {if($2 != ++n * 10000)exit 2; next}
    /^axiom / {next}
    /^Replayed 279034 public theorems$/ {complete++; next}
    {exit 2}
    END {if(n!=27 || complete!=1)exit 2}' lean.log
awk -F '\t' '
    NF!=7 || $1!="D1" || ($2,$3) in names {exit 2}
    {names[$2,$3]=1}
    $2=="lean" {n++; if(index($4,"Mathlib.")==1)m++;next}
    $2=="rocq" && $3~/^Stdlib\./ {s++;next}
    $2=="rocq" && $3~/^mathcomp\./ {b++;next}
    {exit 2}
    END {
        if(n!=279034 || m!=230560 || s!=9853 || b!=7732)exit 2
        print "Native index",n+s+b,"Lean",n,"including Mathlib",m,"Stdlib",s,"MathComp",b
    }' math-public.ir math-boot.ir
