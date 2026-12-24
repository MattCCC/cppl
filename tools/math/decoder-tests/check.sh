#!/usr/bin/env bash
# SPEC: CXXTYPE-006, CXXTYPE-011, CXXTYPE-012. Synthetic declarations only.
set -euo pipefail
export LC_ALL=C
here=$(cd "$(dirname "$0")/.." && pwd)
run=$(mktemp -d "$PWD/decoder.XXXXXXXX")
cd "$run"
bash "$here/decoder-tests/dictionary.sh"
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
grep -Fq ' ==> contains(s2, item))' set.out
grep -Fxq 'Set.other type-or-instance' set.err
[[ $(wc -l < set.out) -eq 1 ]]

# Pass the actual nonmembership or disjointness proof to constructors.
# Mutations retain the number of binders and change the observed operand.
awk '
function ty(i){return "a:1 c:" fam "@[u] v:" i " "}
function member(i){return "a:5 c:Membership.mem@[u%2C%20u] v:" i " " ty(i) "a:1 c:" fam ".instMembership@[u] v:" i " "}
function emit(id,tree){print "D1","lean",fam "." id,"Test",tree,"-","-"}
BEGIN {
    OFS="\t"
    fam="Finset"
    base="h:A u:u+1 p:s " ty(0)
    ph=base "p:x v:1 p:y v:2 p:h a:1 c:Not " member(3) "v:2 v:1 "
    cons=member(4) "a:4 c:Finset.cons@[u] v:4 "
    emit("cons_ok",ph cons "v:2 v:3 v:0 v:2")
    emit("other_key",ph cons "v:1 v:3 v:0 v:1")
    emit("not_proof",ph cons "v:2 v:3 v:1 v:2")
    pair=base "p:t " ty(1) "p:h a:5 c:Disjoint@[u] " ty(2) "a:1 c:Finset.partialOrder@[u] v:2 a:1 c:Finset.instOrderBot@[u] v:2 v:1 v:0 "
    subSet="a:4 c:HasSubset.Subset@[u] " ty(3) "a:1 c:Finset.instHasSubset@[u] v:3 v:2 a:4 c:Finset.disjUnion@[u] v:3 "
    emit("union_ok",pair subSet "v:2 v:1 v:0")
    emit("wrong_pair",pair subSet "v:2 v:2 v:0")
    late=base "j:d a:1 c:DecidableEq@[u+1] v:1 a:3 c:Eq@[u+1] " ty(2) "a:4 c:Union.union@[u] " ty(2) "a:2 c:Finset.instUnion@[u] v:2 "
    emit("late",late "v:0 v:1 v:1 v:1")
    emit("wrong_dec",late "v:1 v:1 v:1 v:1")
    fam="Set"
    base="h:A u:u+1 p:s " ty(0)
    ex=base "p:h a:2 c:Set.Nonempty@[u] v:1 v:0 a:2 c:Exists@[u+1] v:2 l:x "
    emit("witness",ex "v:2 " member(3) "v:2 v:0")
    emit("wrong_lambda",ex "v:1 " member(3) "v:2 v:0")
    emit("choice",base "p:t " ty(1) "a:3 c:Eq@[u+1] " ty(2) "a:4 c:Set.ite@[u] v:2 v:1 v:0 v:0 v:0")
    emit("distinct",base "a:2 c:Iff a:2 c:Set.Nontrivial@[u] v:1 v:0 a:1 c:Not a:2 c:Set.Subsingleton@[u] v:1 v:0")
}' > scoped.ir
awk -v rejected=scoped.err -f "$here/finset.awk" scoped.ir > scoped.out
[[ $(wc -l < scoped.out) -eq 6 && $(wc -l < scoped.err) -eq 5 ]]
for name in other_key not_proof wrong_pair; do
    grep -Fxq "Finset.$name proof" scoped.err
done
grep -Fxq 'Finset.wrong_dec type-or-instance' scoped.err
grep -Fxq 'Set.wrong_lambda type-or-instance' scoped.err
grep -Fq 'expects ((!contains(s2, e3))) proves (((e3 == e3) || contains(s2, e3)))' scoped.out
grep -Fq '(exists (@Z e4) { contains(s2, e4) })' scoped.out
grep -Fq '((contains(s3, item) && contains(s2, item)) || (contains(s3, item) && (!contains(s2, item))))' scoped.out
grep -Fq '(exists (@Z i) { (exists (@Z j)' scoped.out
grep -Fq '(forall (@Z i) { (forall (@Z j)' scoped.out

awk '
function projection(name){return "a:2 c:" name level " " ty}
BEGIN {
    OFS="\t"
    level="@[u]"
    ty="a:1 c:Finset@[u] v:2 "
    base="h:A u:u+1 p:s a:1 c:Finset@[u] v:0 j:d a:1 c:DecidableEq@[u+1] v:1 "
    sym="a:5 c:symmDiff@[u] " ty projection("SemilatticeSup.toMax") projection("Lattice.toSemilatticeSup")
    sym=sym "a:2 c:Finset.instLattice@[u] v:2 v:0 a:2 c:Finset.instSDiff@[u] v:2 v:0 v:1 v:1 "
    empty="a:2 c:EmptyCollection.emptyCollection@[u] " ty "a:1 c:Finset.instEmptyCollection@[u] v:2"
    tree=base "a:3 c:Eq@[u+1] " ty sym empty
    print "D1","lean","Finset.cancel","Test",tree,"-","-"
    sub(/instSDiff/,"instUnion",tree)
    print "D1","lean","Finset.wrong_diff","Test",tree,"-","-"
    level="@[0]"
    ty="a:1 c:Set@[0] c:Int "
    hn="a:3 c:HNot.hnot@[0] " ty projection("BiheytingAlgebra.toHNot")
    hn=hn projection("CompletelyDistribLattice.toBiheytingAlgebra") projection("CompleteAtomicBooleanAlgebra.toCompletelyDistribLattice")
    hn=hn "a:1 c:Set.instCompleteAtomicBooleanAlgebra@[0] c:Int "
    tree="p:s " ty "a:3 c:Eq@[1] " ty hn hn "v:0 v:0"
    print "D1","lean","GenericSet.double","Test",tree,"-","double"
    sub(/toHNot/,"toHImp",tree)
    print "D1","lean","GenericSet.other","Test",tree,"-","other"
}' > algebra.ir
awk -v rejected=algebra.err -f "$here/finset.awk" algebra.ir > algebra.out
[[ $(wc -l < algebra.out) -eq 2 && $(wc -l < algebra.err) -eq 2 ]]
grep -Fq '(contains(s2, item) != contains(s2, item))' algebra.out
grep -Fq '(!(!contains(s1, item)))' algebra.out
grep -Fxq 'Finset.wrong_diff type-or-instance' algebra.err
grep -Fxq 'GenericSet.other type-or-instance' algebra.err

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
[[ $(wc -l < fin.out) -eq 1 ]]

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
[[ $(wc -l < scalar.out) -eq 5 ]]

printf '%s\n' \
    'Nat.bottom: forall n : nat, @eq nat (Nat.min n O) O' \
    'Z.floor: forall z : Z, Z.le Z0 (Z.max Z0 z)' \
    'Z.mixed: forall z n@nat : Z, @eq Z (toZ (Nat.max n O)) (toZ n)' \
    'Nat.divide: forall n : nat, @eq nat (Nat.tdiv n O) O' \
    'Z.modulus: forall z : Z, @eq Z (Z.tmod z Z0) (Z.add z Z0)' \
    'Nat.divides: forall n : nat, iff (dvd O n) (@eq nat n O)' > zero.trees
awk -v rejected=zero.err -f "$here/translate.awk" zero.trees > zero.out
[[ ! -s zero.err && $(wc -l < zero.out) -eq 6 ]]
grep -Fq '((n <= @N(0)) ? n : @N(0))' zero.out
grep -Fq '((@Z(0) >= z) ? @Z(0) : z)' zero.out
grep -Fq '@Z(((n >= @N(0)) ? n : @N(0)))' zero.out
grep -Fq 'math_Nat_divide(@N n) proves ((@N(0) == 0));' zero.out
grep -Fq 'math_Z_modulus(@Z z) proves ((z == (z + 0)));' zero.out
grep -Fq '((n == 0) ==> (n == 0))' zero.out
if grep -Eq '[/%]' zero.out; then exit 1; fi

# Formal application spines. In the first theorem the Nat binder moves
# past a proof. Its de Bruijn level must still count that proof.
awk 'BEGIN {
    OFS="\t"
    x="p:x c:Nat "
    prime="a:1 c:Nat.Prime "
    both="a:2 c:Nat.Coprime "
    mod="a:3 c:Nat.ModEq "
    zero="a:3 c:OfNat.ofNat@[0] c:Nat n:0 a:1 c:instOfNatNat n:0 "
    add="a:6 c:HAdd.hAdd@[0%2C%200%2C%200] c:Nat c:Nat c:Nat a:2 c:instHAdd@[0] c:Nat c:instAddNat "
    neg="a:1 c:Int.negSucc "
    tree=x "p:h " prime "v:0 p:y c:Nat p:k " both "v:2 v:0 " both "v:1 v:3"
    print "D1","lean","Nat.scope","Test",tree,"-","-"
    print "D1","lean","Nat.residue","Test",x mod "v:0 " add "v:0 v:0 v:0","-","-"
    print "D1","lean","Nat.mod_zero","Test",x mod zero "v:0 " add "v:0 " zero,"-","-"
    print "D1","lean","Nat.neg","Test",x "a:3 c:Ne@[1] c:Int " neg "v:0 a:1 c:Int.ofNat v:0","-","-"
    sub(/v:2/,"v:1",tree)
    print "D1","lean","Nat.proof","Test",tree,"-","-"
    print "D1","lean","Int.wrong","Test","p:x c:Int " prime "v:0","-","-"
    print "D1","lean","Nat.truncated","Test",x mod "v:0 v:0","-","-"
    print "D1","lean","Nat.arity","Test",x "a:2 c:Nat.Prime v:0 v:0","-","-"
    print "D1","lean","Nat.bad_sort","Test",x both "v:0 " neg "v:0","-","-"
    sub(/instAddNat/,"instMulNat",add)
    print "D1","lean","Nat.instance","Test",x prime add "v:0 v:0","-","-"
}' > natural.ir
awk -v rejected=natural.err -f "$here/decode.awk" natural.ir > natural.trees
[[ $(wc -l < natural.err) -eq 6 && $(wc -l < natural.trees) -eq 4 ]]
grep -Fxq 'lean Nat.proof natural-operand' natural.err
grep -Fxq 'lean Int.wrong natural-operand' natural.err
grep -Fxq 'lean Nat.instance instance' natural.err
awk -v rejected=natural.refused -f "$here/translate.awk" natural.trees > natural.out
[[ ! -s natural.refused && $(wc -l < natural.out) -eq 4 ]]
grep -Fq '((2 <= x) && (forall (@N factor) { ((x <= (factor + 2)) || ((x % (factor + 2)) != 0)) }))' natural.out
grep -Fq '(forall (@N factor) { (((x % (factor + 2)) != 0) || ((y % (factor + 2)) != 0)) })' natural.out
grep -Fq '((x == 0) ? ((x + x) == x) : (((x + x) % x) == (x % x)))' natural.out
grep -Fq 'math_Nat_mod_zero(@N x) proves ((x == (x + 0)));' natural.out
grep -Fq '(!((0 - (@Z(x) + 1)) == @Z(x)))' natural.out

# Nested quantifiers must bind their own de Bruijn slots. A proof still
# occupies a slot but cannot be used as an arithmetic operand.
awk 'BEGIN {
    OFS="\t"
    x="p:x c:Nat "
    some="a:2 c:Exists@[1] c:Nat l:x c:Nat "
    lt="a:4 c:LT.lt@[0] c:Nat c:instLTNat "
    eq="a:3 c:Eq@[1] c:Nat "
    tree=x some "p:x c:Nat p:h " lt "v:0 v:1 " lt "v:1 v:3"
    print "D1","lean","Nat.bound","Test",tree,"-","-"
    sub(/v:1 v:3$/,"v:0 v:3",tree)
    print "D1","lean","Nat.badProof","Test",tree,"-","-"
    sub(/l:x c:Nat/,"l:x c:Int",some)
    print "D1","lean","Nat.badDomain","Test",x some eq "v:0 v:1","-","-"
    lit="a:3 c:OfNat.ofNat@[0] c:Nat n:1000000 a:1 c:instOfNatNat n:1000000"
    print "D1","lean","Nat.tooLarge","Test",x eq "v:0 " lit,"-","-"
    z="p:x i:Corelib.Numbers.BinNums.Z:0 "
    high="a:2 c:Stdlib.ZArith.BinInt.Z.gt v:0 "
    two="a:1 k:Corelib.Numbers.BinNums.Z:0:2 a:1 k:Corelib.Numbers.BinNums.positive:0:2 k:Corelib.Numbers.BinNums.positive:0:3"
    print "D1","rocq","Stdlib.ZArith.BinInt.Z.above","Test",z high two,"-","-"
    sub(/positive:0:3$/,"positive:0:4",two)
    print "D1","rocq","Stdlib.ZArith.BinInt.Z.invalid","Test",z high two,"-","-"
}' > quantified.ir
awk -v rejected=q.err -f "$here/decode.awk" quantified.ir > q.trees
grep -Fxq 'lean Nat.badProof dependent-proof' q.err
grep -Fxq 'lean Nat.badDomain existential-predicate' q.err
grep -Fxq 'lean Nat.tooLarge literal' q.err
grep -Fxq 'rocq Stdlib.ZArith.BinInt.Z.invalid positive-literal' q.err
awk -v rejected=q.refused -f "$here/translate.awk" q.trees > q.out
[[ ! -s q.refused && $(wc -l < q.out) -eq 2 ]]
grep -Fq 'exists (@N witness1) { (forall (@N witness2) { ((!(witness2 < witness1)) || (witness2 < x))' q.out
grep -Fq 'proves ((@Z(2) < x))' q.out

# Validate concrete structures, the direction of divisibility and zero.
awk 'BEGIN {
    OFS="\t"
    x="p:x c:Nat "
    eq="a:3 c:Eq@[1] c:Nat "
    odd="a:3 c:Odd@[0] c:Nat c:Nat.instSemiring v:0"
    print "D1","lean","Nat.parity","Test",x odd,"-","-"
    sub("Nat.instSemiring","instSemiringNat",odd)
    print "D1","lean","Nat.badParity","Test",x odd,"-","-"
    for(i=0;i<2;i++){
        op=i?"gcd":"lcm"
        print "D1","lean","Nat." op "Test","Test",x "p:y c:Nat p:z c:Nat " eq "a:2 c:Nat." op " v:2 v:1 v:0","-","-"
    }
    print "D1","lean","Nat.badUnit","Test",x "a:3 c:IsAddUnit@[0] c:Nat c:Nat.instMonoid v:0","-","-"
    print "D1","lean","Nat.badGcd","Test",x eq "a:2 c:Nat.gcd v:0 v:1 v:0","-","-"
}' > factors.ir
awk -v rejected=factors.err -f "$here/decode.awk" factors.ir > factors.trees
grep -Fxq 'lean Nat.badParity instance' factors.err
grep -Fxq 'lean Nat.badUnit instance' factors.err
grep -Fxq 'lean Nat.badGcd natural-operand' factors.err
awk -v rejected=factors.refused -f "$here/translate.awk" factors.trees > factors.out
[[ ! -s factors.refused && $(wc -l < factors.out) -eq 3 ]]
grep -Fq 'proves (((x % 2) != 0))' factors.out
grep -F 'Nat.gcdTest' factors.out | grep -F '(x % z)' | { grep -Fq '(z % divisor)' && cat > /dev/null; }
grep -F 'Nat.lcmTest' factors.out | grep -F '(z % x)' | { grep -Fq '(divisor % z)' && cat > /dev/null; }
awk 'BEGIN {
    OFS="\t"
    z="i:Corelib.Numbers.BinNums.Z:0 "
    eq="a:3 i:Corelib.Init.Logic.eq:0 " z
    gc="a:2 c:Stdlib.ZArith.BinInt.Z.gcd "
    print "D1","rocq","Stdlib.ZArith.BinInt.Z.signed","opaque","p:x " z "p:y " z eq gc "v:1 v:0 v:0","-","-"
    bind="p:x c:Int p:y c:Int "
    eq="a:3 c:Eq@[1] c:Nat "
    lc="a:2 c:Int.lcm "
    print "D1","lean","Int.pair","Test",bind eq lc "v:1 v:0 " lc "v:0 v:1","-","-"
    print "D1","lean","Int.wrong","Test",bind eq lc "v:1 v:0 v:0","-","-"
    print "D1","lean","Int.strict","Test",bind "a:1 c:Not s:z c:Int a:3 c:Eq@[1] c:Int v:2 v:0","-","-"
}' > graphs.ir
awk -v rejected=graphs.err -f "$here/decode.awk" graphs.ir > graphs.trees
grep -Fxq 'lean Int.wrong natural-operand' graphs.err
awk -v rejected=graphs.refused -f "$here/translate.awk" graphs.trees > graphs.out
[[ ! -s graphs.refused && $(wc -l < graphs.out) -eq 3 ]]
grep -F 'Z.signed' graphs.out | grep -F '(y >= 0)' | { grep -Fq '(forall (@Z divisor)' && cat > /dev/null; }
grep -F 'Z.pair' graphs.out | grep -F 'divisor % @N(' | { grep -Fq '(forall (@N divisor)' && cat > /dev/null; }
grep -F 'Z.strict' graphs.out | { grep -Fq '(forall (@Z witness1) { (x == witness1) })' && cat > /dev/null; }

# A routed List Nat specialization is tied to the exact nested theorem.
awk 'BEGIN {
    OFS="\t"
    seq="a:1 c:List@[0] c:Nat "
    len="a:2 c:List.length@[0] c:Nat "
    tree="p:n c:Nat p:s " seq "a:3 c:Eq@[1] c:Nat " len "v:0 v:1"
    print "D1","lean","NestedNat.List.probe_check","Test",tree,"-","List.probe_check"
}' > nested-list.ir
awk -v routeCollections=1 -v rejected=nested-list.err -f "$here/direct.awk" \
    -f "$here/list.awk" nested-list.ir > nested-list.out
grep -Fq 'math_List_natural_probe_ucheck(@N n1, @Seq<@N> s2)' nested-list.out
[[ ! -s nested-list.err ]]
sed 's/List.probe_check$/List.wrong/' nested-list.ir > wrong-list.ir
if awk -v routeCollections=1 -v rejected=wrong-list.err -f "$here/direct.awk" \
        -f "$here/list.awk" wrong-list.ir > wrong-list.out; then
    exit 1
fi
[[ ! -s wrong-list.out ]]

# Function arguments cross two distinct universe slots. A term slot
# cannot be passed as a type or substituted for the function binder.
awk 'BEGIN {
    OFS="\t"
    args="h:A u:u+1 h:B u:v+1 p:f p:x v:1 v:1 p:s a:1 c:Set@[u] v:2 p:t a:1 c:Set@[v] v:2 "
    op="a:5 c:Set.MapsTo@[u%2C%20v] "
    print "D1","lean","Set.mapOK","Test",args op "v:4 v:3 v:2 v:1 v:0","-","-"
    print "D1","lean","Set.badType","Test",args op "v:4 v:2 v:2 v:1 v:0","-","-"
    print "D1","lean","Set.badMap","Test",args op "v:4 v:3 v:1 v:1 v:0","-","-"
    sub("20v","20z",op)
    print "D1","lean","Set.badLevel","Test",args op "v:4 v:3 v:2 v:1 v:0","-","-"
}' > map.ir
awk -v rejected=map.err -f "$here/finset.awk" map.ir > map.out
grep -Fxq 'Set.badType type-or-instance' map.err
grep -Fxq 'Set.badMap role' map.err
grep -Fxq 'Set.badLevel map-signature' map.err
[[ $(wc -l < map.out) -eq 1 ]]
grep -Fq '(!contains(s4, item)) || contains(s5, (contains(m3, item) ? at(m3, item) : @Z(0)))' map.out

# Quantifier domains use the enclosing context. Their bodies shift both
# the bound and the outer index by one de Bruijn slot.
awk 'BEGIN {
    OFS="\t"
    bind="p:n c:Nat p:i a:1 c:Fin v:0 "
    quant="a:2 c:Exists@[1] a:1 c:Fin v:1 l:j a:1 c:Fin "
    body=" a:3 c:Eq@[1] a:1 c:Fin v:2 v:1 v:0"
    print "D1","lean","Fin.witness","Test",bind quant "v:1" body,"-","-"
    print "D1","lean","Fin.mismatch","Test",bind quant "v:0" body,"-","-"
    print "D1","lean","Fin.escape","Test",bind quant "v:1" body " v:0","-","-"
    prop="a:3 c:Eq@[1] a:1 c:Fin v:1 v:0 a:3 c:Fin.ofNat v:1 v:0 v:1"
    print "D1","lean","Fin.badInstance","Test",bind prop,"-","-"
}' > fin.ir
awk -v rejected=fin.err -f "$here/fin.awk" fin.ir > fin.out
[[ $(wc -l < fin.out) -eq 1 ]]
grep -Fq '(exists (@N w3) { ((w3 < n1) && (i2 == w3)) })' fin.out
grep -Fxq 'Fin.mismatch quantifier' fin.err
grep -Fxq 'Fin.escape trailing' fin.err
grep -Fxq 'Fin.badInstance type-or-instance' fin.err

awk 'BEGIN {
    OFS="\t"
    p="p:a c:Int p:b c:Int a:2 c:Set.Nonempty@[0] c:Int a:4 c:Set.uIcc@[0] c:Int "
    print "D1","lean","IntervalInt.unordered","Test",p "c:instLatticeInt v:1 v:0","-","Set.unordered"
    print "D1","lean","IntervalInt.wrong","Test",p "c:instLatticeNat v:1 v:0","-","Set.wrong"
}' > interval.ir
awk -v rejected=interval.err -f "$here/interval.awk" interval.ir > interval.out
[[ $(wc -l < interval.out) -eq 1 ]]
grep -Fq '(exists (@Z z) { (((a1 <= z) && (z <= a2)) || ((a2 <= z) && (z <= a1))) })' interval.out
grep -Fxq 'IntervalInt.wrong type-or-instance' interval.err

# The index has Sort v, so v must be 1 when specialized to integers.
awk 'BEGIN {
    OFS="\t"
    bind="h:A u:u+1 h:I u:v p:r p:i v:0 a:1 c:Set@[u] v:2 p:x v:2 "
    mem="a:5 c:Membership.mem@[u%2C%20u] v:3 a:1 c:Set@[u] v:3 a:1 c:Set.instMembership@[u] v:3 "
    un="a:3 c:Set.iUnion@[u%2C%20v] v:3 v:2 v:1 v:0"
    print "D1","lean","Set.family","Test",bind mem un,"-","-"
    print "D1","lean","Set.indexRole","Test",bind mem "a:3 c:Set.iInter@[u%2C%20v] v:3 v:2 v:0 v:0","-","-"
    sub("u:v ","u:u ",bind)
    print "D1","lean","Set.conflict","Test",bind mem un,"-","-"
    bind="h:A u:a+1 h:B u:b+1 h:C u:c+1 p:g p:i v:2 p:j v:2 v:2 p:x v:3 p:y v:3 p:z v:3 "
    op="a:3 c:Eq@[c+1] v:4 a:2 v:3 v:2 v:1 v:0"
    print "D1","lean","Set.binary","Test",bind op,"-","-"
    sub("p:j v:2","p:j v:0",bind)
    print "D1","lean","Set.dependent","Test",bind op,"-","-"
}' > family.ir
awk -v rejected=family.err -f "$here/finset.awk" family.ir > family.out
[[ $(wc -l < family.out) -eq 2 ]]
grep -Fq '(exists (@Z e5) { (contains(r3, e5) && contains(at(r3, e5), e4)) })' family.out
grep -Fq 'contains(b4, e5) && contains(at(b4, e5), e6)' family.out
grep -Fxq 'Set.conflict universe' family.err
grep -Fxq 'Set.indexRole role' family.err
grep -q '^Set.dependent ' family.err

awk 'BEGIN {
    OFS="\t"
    bind="h:A u:u+1 p:s a:1 c:Array@[u] v:0 p:t a:1 c:Array@[u] v:1 p:i c:Nat "
    lt="p:h a:4 c:LT.lt@[0] c:Nat c:instLTNat v:0 a:2 c:Array.size@[u] v:3 v:2 "
    eq="a:3 c:Eq@[1] c:Nat a:2 c:Array.size@[u] v:4 "
    erase="a:4 c:Array.eraseIdx@[u] v:4 v:3 v:1 v:0 "
    rhs="a:2 c:Array.size@[u] v:4 v:3"
    print "D1","lean","Array.erase","Test",bind lt eq erase rhs,"-","-"
    sub("v:3 v:1","v:2 v:1",erase)
    print "D1","lean","Array.wrongSource","Test",bind lt eq erase rhs,"-","-"
    sub("Array.eraseIdx","Array.eraseIdxUnsafe",erase)
    print "D1","lean","Array.wrongOp","Test",bind lt eq erase rhs,"-","-"
}' > arrays.ir
awk -v routeCollections=1 -v rejected=arrays.err -f "$here/direct.awk" -f "$here/list.awk" arrays.ir > arrays.out
[[ $(wc -l < arrays.out) -eq 1 ]]
grep -Fq 'math_List_array_erase(' arrays.out
grep -Fxq 'List.array_wrongSource bound-proof' arrays.err
grep -q '^List.array_wrongOp ' arrays.err

awk 'BEGIN {
    OFS="\t"
    args="h:A u:u+1 h:B u:v+1 p:f p:x v:1 v:1 "
    one="a:3 c:Function.Injective@[u+1%2C%20v+1] "
    print "D1","lean","Set.globalOK","Test",args one "v:2 v:1 v:0","-","-"
    print "D1","lean","Set.badFunction","Test",args one "v:2 v:1 v:1","-","-"
    sub("20v[+]1","20v",one)
    print "D1","lean","Set.badUniverse","Test",args one "v:2 v:1 v:0","-","-"
    args="h:A u:u+1 h:p p:x v:0 c:Bool h:s a:1 c:Array@[u] v:1 h:t a:1 c:Array@[u] v:2 "
    all="a:3 c:Eq@[1] c:Bool a:5 c:Array.all@[u] v:3 v:1 v:2 "
    start="a:3 c:OfNat.ofNat@[0] c:Nat n:0 a:1 c:instOfNatNat n:0 "
    stop="a:2 c:Array.size@[u] v:3 "
    print "D1","lean","Array.every","Test",args all start stop "v:1 c:Bool.true","-","-"
    print "D1","lean","Array.other","Test",args all start stop "v:0 c:Bool.true","-","-"
    gsub("n:0","n:1",start)
    print "D1","lean","Array.suffix","Test",args all start stop "v:1 c:Bool.true","-","-"
}' > new.ir
grep 'Set\.' new.ir | awk -v rejected=global.err -f "$here/finset.awk" > global.out
[[ $(wc -l < global.out) -eq 1 ]]
grep -Fq 'contains(m3, arg1) ? at(m3, arg1) : arg1' global.out
grep -Fxq 'Set.badFunction role' global.err
grep -Fxq 'Set.badUniverse proposition' global.err
grep 'Array\.' new.ir | awk -v routeCollections=1 -v rejected=ranges.err -f "$here/direct.awk" -f "$here/list.awk" > ranges.out
[[ $(wc -l < ranges.out) -eq 1 ]]
grep -Fq 'math_List_array_every(' ranges.out
grep -Fxq 'List.array_other range' ranges.err
grep -q '^List.array_suffix ' ranges.err

# Absence is distinct from a present zero. An optional lookup must
# carry the standard decision procedure for precisely its operands.
awk 'BEGIN {
    OFS="\t"
    bind="h:A u:u+1 h:s a:1 c:List@[u] v:0 h:i c:Nat h:j c:Nat "
    eq="a:3 c:Eq@[u+1] a:1 c:Option@[u] v:3 "
    get="a:7 c:GetElem?.getElem?@[u%2C%200%2C%20u] a:1 c:List@[u] v:3 c:Nat v:3 "
    get=get "l:s a:1 c:List@[u] v:3 l:i c:Nat a:4 c:LT.lt@[0] c:Nat c:instLTNat v:0 "
    get=get "a:2 c:List.length@[u] v:5 v:1 a:1 c:List.instGetElem?NatLtLength@[u] v:3 v:2 v:1 "
    none="a:1 c:Option.none@[u] v:3"
    test="a:5 c:ite@[u+1] a:1 c:Option@[u] v:3 a:4 c:LT.lt@[0] c:Nat c:instLTNat v:1 v:0 "
    test=test "a:2 c:Nat.decLt v:1 v:0 "
    print "D1","lean","List.absent","Test",bind eq get none,"-","-"
    print "D1","lean","List.branch","Test",bind eq get test get none,"-","-"
    sub("decLt v:1 v:0","decLt v:0 v:1",test)
    print "D1","lean","List.wrongDecision","Test",bind eq get test get none,"-","-"
    sub("instGetElem[?]","instGetElem",get)
    print "D1","lean","List.wrongLookup","Test",bind eq get none,"-","-"
}' > options.ir
awk -v rejected=options.err -v trace=options.trace -f "$here/list.awk" options.ir > options.out
[[ $(wc -l < options.out) -eq 2 && $(wc -l < options.trace) -eq 2 ]]
grep -Fq 'proves ((!(n3 < size(s2))));' options.out
grep -Fq 'math_List_branch(' options.out
grep -Fxq 'List.wrongDecision type-or-instance' options.err
grep -Fxq 'List.wrongLookup type-or-instance' options.err

# Specialized interval domains. Positive Nat and Int instances must
# agree on strict endpoints, but subtraction differs at the lower bound.
awk 'BEGIN {
    OFS="\t"
    bind="p:a c:Nat p:b c:Nat "
    set="a:1 c:Finset@[0] c:Nat "
    interval="a:5 c:Finset.Ico@[0] c:Nat c:Nat.instPreorder c:Nat.instLocallyFiniteOrder "
    subtr="a:6 c:HSub.hSub@[0%2C%200%2C%200] c:Nat c:Nat c:Nat a:2 c:instHSub@[0] c:Nat c:instSubNat v:1 v:0 "
    mem="a:5 c:Membership.mem@[0%2C%200] c:Nat " set "a:1 c:Finset.instMembership@[0] c:Nat "
    row=bind mem interval subtr "v:1 v:0"
    print "D1","lean","NestedNat.Finset.cut","Test",row,"-","Finset.cut"
    wrong=row;sub("c:instSubNat","c:Int.instSub",wrong)
    print "D1","lean","NestedNat.Finset.cast","Test",wrong,"-","Finset.cast"
    wrong=row;sub("Nat.instLocallyFiniteOrder","Int.instLocallyFiniteOrder",wrong)
    print "D1","lean","NestedNat.Finset.order","Test",wrong,"-","Finset.order"
    wrong=row;sub("Finset.Ico","Set.Ico",wrong)
    print "D1","lean","NestedNat.Finset.mix","Test",wrong,"-","Finset.mix"
}' > intervals.ir
awk -v rejected=intervals.err -f "$here/direct.awk" -f "$here/interval.awk" intervals.ir > intervals.out
[[ $(wc -l < intervals.out) -eq 1 && $(wc -l < intervals.err) -eq 3 ]]
grep -Fq '(((a1 < a2) ? @N(0) : (a1 - a2)) <= a2) && (a2 < a1)' intervals.out
grep -Fxq 'GenericNat.ext_Finset_dcast type-or-instance' intervals.err
grep -Fxq 'GenericNat.ext_Finset_dorder type-or-instance' intervals.err
grep -Fxq 'GenericNat.ext_Finset_dmix set-operation' intervals.err

# Instantiate two distinct type variables in different universes.
# If an operation asks for the wrong slot the shared C++L carrier
# must not conceal the mismatch.
awk 'BEGIN {
    OFS="\t"
    bind="h:A u:u+1 h:B u:v+1 p:x v:1 p:m p:a v:2 a:1 c:Option@[v] v:2 "
    eq="a:3 c:Eq@[v+1] a:1 c:Option@[v] v:2 "
    call="a:1 v:0 v:1 "
    none="a:1 c:Option.none@[v] v:2"
    print "D1","lean","Option.missing","Test",bind eq call none,"-","-"
    print "D1","lean","Option.wrongInput","Test",bind eq "a:1 v:0 v:0 " none,"-","-"
    sub("v:2$","v:3",none)
    print "D1","lean","Option.wrongOutput","Test",bind eq call none,"-","-"
    sub("v[+]1","u+1",eq)
    print "D1","lean","Option.wrongLevel","Test",bind eq call none,"-","-"
}' > lookup.ir
awk -v rejected=lookup.err -f "$here/maps.awk" lookup.ir > lookup.out
[[ $(wc -l < lookup.out) -eq 1 && $(wc -l < lookup.err) -eq 3 ]]
grep -Fq 'math_Option_missing(@Z x3, @Map<@Z,@Z> g4) proves ((!contains(g4, x3)));' lookup.out
grep -Fxq 'Option.wrongInput role' lookup.err
grep -Fxq 'Option.wrongOutput carrier' lookup.err
grep -Fxq 'Option.wrongLevel option-type' lookup.err

awk 'BEGIN {
    OFS="\t"
    bind="h:A u:u h:B u:v h:C u:w p:g p:x v:1 v:1 p:f p:x v:3 v:3 "
    test="a:3 c:Function.Injective@[u%2C%20w] v:4 v:2 "
    comp="a:5 c:Function.comp@[u%2C%20v%2C%20w] v:4 v:3 v:2 "
    print "D1","lean","Function.chain","Test",bind test comp "v:1 v:0","-","-"
    print "D1","lean","Function.reverse","Test",bind test comp "v:0 v:1","-","-"
    sub("u:v ","u:u+1 ",bind)
    print "D1","lean","Function.conflict","Test",bind test comp "v:1 v:0","-","-"
}' > functions.ir
awk -v rejected=functions.err -f "$here/maps.awk" functions.ir > functions.out
[[ $(wc -l < functions.out) -eq 1 ]]
grep -Fq 'contains(f4, (contains(f5, arg1) ? at(f5, arg1) : arg1))' functions.out
grep -Fxq 'Function.reverse role' functions.err
grep -Fxq 'Function.conflict universe-conflict' functions.err
# A previous decoder crashed only on mixed batches. Check both orders,
# including state after a rejected declaration and before a valid record.
for pair in "functions lookup" "lookup functions"; do
    read -r first second <<< "$pair"
    awk -v rejected=mixed.err -f "$here/maps.awk" "$first.ir" "$second.ir" > mixed.out
    cat "$first.err" "$second.err" | cmp - mixed.err
    cat "$first.out" "$second.out" | cmp - mixed.out
done

awk 'BEGIN {
    OFS="\t"
    bind="p:n c:Nat p:x c:Int "
    scale="a:6 c:HSMul.hSMul@[0%2C%200%2C%200] c:Nat c:Int c:Int a:3 c:instHSMul@[0%2C%200] c:Nat c:Int "
    op="a:2 c:AddMonoid.toNatSMul@[0] c:Int c:Int.instAddMonoid v:1 v:0"
    prefix=bind "a:3 c:Eq@[1] c:Int v:0 " scale
    print "D1","lean","Nat.scaled","Test",prefix op,"-","-"
    sub("Int.instAddMonoid","Int.instMonoid",op)
    print "D1","lean","Nat.badScale","Test",prefix op,"-","-"
    q="p:a c:Bool a:2 c:Exists@[1] c:Bool l:b c:Bool a:3 c:Ne@[1] c:Bool v:1 v:0"
    print "D1","lean","Bool.quant","Test",q,"-","-"
    sub("l:b c:Bool","l:b c:Nat",q)
    print "D1","lean","Bool.badQuant","Test",q,"-","-"
}' > scale.ir
awk -v rejected=scale.err -f "$here/decode.awk" scale.ir > scale.trees
grep -Fxq 'lean Nat.badScale instance' scale.err
grep -Fxq 'lean Bool.badQuant existential-predicate' scale.err
awk -v rejected=scale.refused -f "$here/translate.awk" scale.trees > scale.out
[[ ! -s scale.refused && $(wc -l < scale.out) -eq 2 ]]
grep -Fq '(@Z(n) * x)' scale.out
grep -Fq '(exists (bool witness1)' scale.out

awk 'BEGIN {
    OFS="\t"
    for(i=1;i<=2;++i){
        ty=i==1?"Nat":"Int"
        mul=i==1?"instMulNat":"Int.instMul"
        for(j=1;j<=split("IsSquare IsIdempotentElem IsRegular IsLeftRegular IsRightRegular",f," ");j++){
            a="p:x c:" ty " a:3 c:" f[j] "@[0] c:" ty " c:"
            print "D1","lean",ty "." f[j],"Test",a mul " v:0","-","-"
            print "D1","lean",ty ".bad" f[j],"Test",a "Wrong.mul v:0","-","-"
        }
    }
}' > regular.ir
awk -v rejected=regular.err -f "$here/decode.awk" regular.ir > regular.trees
[[ $(grep -c ' instance$' regular.err) == 10 ]]
awk -v rejected=regular.refused -f "$here/translate.awk" regular.trees > regular.out
[[ ! -s regular.refused && $(wc -l < regular.out) -eq 10 ]]
grep -Fq '(exists (@N witness1) { (x == (witness1 * witness1)) })' regular.out
grep -Fq '(exists (@Z witness1) { (x == (witness1 * witness1)) })' regular.out
[[ $(grep -Fc '((x * x) == x)' regular.out) == 2 ]]
[[ $(grep -Fc '(!(x == 0))' regular.out) == 6 ]]

# Only open the first positive existential. The second offset stays local.
awk 'BEGIN {
    p="(exists (@N offset) { (offset < size(s)) })"
    a="List.test\tlaw math_List_test(@Seq<@Z> s) expects ("
    b=") proves ((size(s) > 0));"
    print a "(" p " && " p ")" b
    print a "(" p " || " p ")" b
    print a "(" p " ==> " p ")" b
    print a "(!" p ")" b
    print a "(exists (@N offset) { " p " })" b
    print a p ") proves ((startIndex == 1));"
}' | awk -v trial=1 -v exposeOffset=1 -f "$here/guard-form.awk" > offsets.out
[[ $(wc -l < offsets.out) -eq 1 ]]
grep -Fq '@N startIndex) expects (((startIndex < size(s)) && (exists (@N offset) { (offset < size(s)) }))) proves ((size(s) > 0));' offsets.out

awk 'BEGIN {
    OFS="\t"
    nat="i:Corelib.Init.Datatypes.nat:0 "
    mc="mathcomp.boot.ssrnat."
    op="a:4 c:Corelib.ssr.ssrfun.left_distributive " nat nat "c:" mc "subn c:" mc "maxn"
    print "D1","rocq",mc "left","opaque",op,"-","-"
    print "D1","rocq",mc "extra","opaque",op " v:0","-","-"
    sub("left_distributive","right_distributive",op)
    print "D1","rocq",mc "right","opaque",op,"-","-"
    sub("maxn","leq",op)
    print "D1","rocq",mc "relation","opaque",op,"-","-"
    sub("nat:0","bool:0",op)
    print "D1","rocq",mc "domain","opaque",op,"-","-"
}' > operators.ir
awk -v rejected=operators.err -f "$here/decode.awk" operators.ir > operators.out
[[ $(wc -l < operators.out) -eq 2 ]]
grep -Fxq 'MC.left: forall x y z : nat, (@eq nat (Nat.sub (Nat.max x y) z) (Nat.max (Nat.sub x z) (Nat.sub y z)))' operators.out
grep -Fxq 'MC.right: forall x y z : nat, (@eq nat (Nat.sub x (Nat.max y z)) (Nat.max (Nat.sub x y) (Nat.sub x z)))' operators.out
grep -Fxq 'rocq mathcomp.boot.ssrnat.extra ssrfun-signature' operators.err
grep -Fxq 'rocq mathcomp.boot.ssrnat.relation ssrfun-operation' operators.err
grep -Fxq 'rocq mathcomp.boot.ssrnat.domain ssrfun-domain' operators.err
