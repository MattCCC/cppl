#!/usr/bin/env bash
# SPEC: CXXTYPE-006, CXXTYPE-011, CXXTYPE-012. Synthetic declarations only.
set -euo pipefail
export LC_ALL=C
here=$(cd "$(dirname "$0")/.." && pwd)
run=$(mktemp -d "$PWD/decoder.XXXXXXXX")
cd "$run"
awk 'BEGIN {
    OFS="\t"
    dom="a:1 c:Set@[u] v:1 "
    bind="h:A u:u+1 p:s a:1 c:Set@[u] v:0 "
    union="a:4 c:Union.union@[u] " dom "a:1 c:Set.instUnion@[u] v:1 v:0 v:0"
    tree=bind "a:3 c:Eq@[u+1] " dom union " v:0"
    print "D1","lean","Set.union_self","Test",tree,"-","-"
    sub("instUnion","instInter",tree)
    print "D1","lean","Set.other","Test",tree,"-","-"
}' > set.ir
awk -v rejected=set.err -f "$here/finset.awk" set.ir > set.out
grep -Fq ' -> (contains(s2, item)))' set.out
grep -Fxq 'Set.other type-or-instance' set.err
[[ $(wc -l < set.out) == 1 ]]

awk 'BEGIN {
    OFS="\t"
    n="a:1 c:Nat.succ v:0 "
    fin="a:1 c:Fin " n
    zero="a:3 c:OfNat.ofNat@[0] " fin "n:0 a:3 c:Fin.instOfNat " n "a:1 c:Nat.instNeZeroSucc v:0 n:0 "
    tree="p:n c:Nat a:3 c:Eq@[1] " fin "a:2 c:Fin.rev " n zero "a:1 c:Fin.last v:0"
    print "D1","lean","Fin.reverse_zero","Test",tree,"-","-"
    sub("instNeZeroSucc","instOther",tree)
    print "D1","lean","Fin.other","Test",tree,"-","-"
}' > fin.ir
awk -v rejected=fin.err -f "$here/fin.awk" fin.ir > fin.out
grep -Fq '((n1 + 1) - (@N(0) + 1))' fin.out
grep -Fxq 'Fin.other decision' fin.err
[[ $(wc -l < fin.out) == 1 ]]

printf '%s\n' \
    'MC.three: forall n : nat, @eq nat (Nat.add n (S (S (S O)))) (Nat.add (S (S (S O))) n)' \
    'BN.two: forall n : nat, @eq nat (Nat.mul n (twice (S O))) (Nat.add n n)' \
    'Nat.rem: forall n : nat, @eq nat (Nat.tmod O n) O' \
    'Z.rem: forall z : Z, @eq Z (Z.emod Z0 z) Z0' \
    'Z.square: forall z : Z, @eq Z (Z.mul z (Z.mul (Zpos xH) (Zpos xH))) z' \
    'Z.invalid: forall z : Z, @eq Z (Z.emod z Z0) z' > trees
awk -v rejected=scalar.err -f "$here/translate.awk" trees > scalar.out
grep -Fq '(@N(2) + 1)' scalar.out
grep -Fq '(2 * @N(1))' scalar.out
grep -Fq '? @N(0) : (@N(0) % n)' scalar.out
grep -Fq '? @Z(0) :' scalar.out
grep -Fq '(@Z(1) * 1)' scalar.out
grep -Fxq 'Z.invalid total-division' scalar.err
[[ $(wc -l < scalar.out) == 5 ]]
