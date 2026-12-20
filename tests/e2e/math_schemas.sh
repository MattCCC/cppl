#!/usr/bin/env bash
# SPEC: SCHEMA-001 SCHEMA-002 SCHEMA-003 SCHEMA-004 SCHEMA-005 SCHEMA-006 SCHEMA-007 SCHEMA-008
set -euo pipefail
cppl=$1
recheck=$2
mkdir -p "$3"
work=$(mktemp -d "$3/math.XXXXXXXX")
cat > "$work/good.math" <<'UNIT'
@structure Ops(@Type T) { @Fn<T,T,T> add; T zero; }
@def keep(@Type A, A n) : A = n;
law neutral(@Level u, @Type<u+1> U, U T, @Instance<Ops<T>> m, @Prop P, T x)
    expects (h : P)
    proves (keep(T,m.add(x,m.zero)) == x);
@instantiate neutral(0,@Type,@Z,Ops(lambda (@Z x,@Z z){ x + z }, @Z(0)), true) as neutral_int;
law read(@Family<@N> F, @N n, F(n) xs, @N i)
    expects (h : i < size(xs), at(xs,i,h) == @N(0))
    proves (at(xs,i,h) == @N(0));
@instantiate read(family (@N k){ @Sized<@N,k> }) as read_n;
@inductive Color { Red; Blue; }
law tag(Color c) proves (match (c){ Red => Red, Blue => Blue } == c);
@instantiate tag() as color_identity;
law apply(@Type T, @Fn<T,T> f, T x) proves (f(x) == x);
@instantiate apply(@Z,lambda (@Z y){y}) as identity_int;
UNIT
"$cppl" --cppl-math "$work/good.math" --cppl-emit-evidence="$work/check.ev" \
    --cppl-emit-projection="$work/runtime.cpp" > "$work/concrete.cpp"
test "$(grep -c '^law ' "$work/concrete.cpp")" = 4
grep -Fq 'size(schemaV2) == schemaV1' "$work/concrete.cpp"
awk '!/^#/ && NF {exit 1}' "$work/runtime.cpp"
"$recheck" "$work/check.ev" > "$work/replay"
grep -Fq '4 proven assumption-free, 0 proven relative to trusted premises, 0 trusted, 0 rejected of 4 obligations,' "$work/replay"
for id in neutral_int read_n color_identity identity_int; do
    grep -Fq "law proposition '$id'" "$work/replay"
done
awk '!edited {edited=sub(/\(refl\)/,"(hyp 99)")} {print}' "$work/check.ev" > "$work/broken.ev"
! cmp -s "$work/check.ev" "$work/broken.ev" || exit 1
if "$recheck" "$work/broken.ev" > "$work/log" 2>&1; then exit 1; fi
grep -Fq REJECTED "$work/log"
reject() {
    if "$cppl" --cppl-math "$work/bad.math" --cppl-emit-evidence="$work/$1.ev" \
        > "$work/out" 2> "$work/error"; then exit 1; fi
    grep -Fq "$2" "$work/error"
    test ! -s "$work/out"
}
sed 's/{y})/{@Z(0)})/' "$work/good.math" > "$work/bad.math"
reject changed-goal kernel-rejection
sed 's/h : i < size(xs), //' "$work/good.math" > "$work/bad.math"
reject missing-bound 'index proof'
sed 's/, @Z(0)), true/), true/' "$work/good.math" > "$work/bad.math"
reject missing-zero 'dictionary arity'
sed 's/Blue => Blue/Red => Blue/' "$work/good.math" > "$work/bad.math"
reject coverage 'duplicate match arm'
if "$cppl" --cppl-math "$work/good.math" -Dtrue=false; then exit 1; fi
printf '%s\n' 'int lambda, family, match, law, proves, expects;' > "$work/words.cpp"
"$cppl" -std=c++20 -fsyntax-only "$work/words.cpp"
# FORALL-002. Preserve the exact rejected specialization of Lean Ne.intro.
printf '%s\n' 'law math_schema_lean_4e652e696e74726f(@Z schemaV0, @Z schemaV1) expects ((((schemaV0 == schemaV1) -> false))) proves ((schemaV0 != schemaV1));' > "$work/arrow.cpp"
"$cppl" -std=c++20 -fsyntax-only "$work/arrow.cpp" --cppl-emit-evidence="$work/arrow.ev"
"$recheck" "$work/arrow.ev" | grep -F '1 proven assumption-free'
sed 's/-> false/-> true/' "$work/arrow.cpp" > "$work/mutant.cpp"
if "$cppl" -std=c++20 -fsyntax-only "$work/mutant.cpp" 2> "$work/mutant.log"; then exit 1; fi
grep -Fq 'kernel-rejection' "$work/mutant.log"

# SPEC: SCHEMA-009 SCHEMA-010 SCHEMA-011 SCHEMA-012
cat > "$work/dependent.math" <<'UNIT'
@quotient Q(@Z x,@Z y) = x == y;
@lift successor(Q x) : @Z = x + @Z(1);
law congruent(Q x,Q y) expects(x==y) proves(successor(x)==successor(y));
@instantiate congruent() as lifted;
law indexed(@N n,@Fin<n> i) proves(value(i)<n);
@instantiate indexed() as bounded;
law first(@N i,@Seq<@Z> s) expects(i<size(s))
 proves(branch(i<size(s),h,at(s,i,h),@Z(0)) == branch(i<size(s),k,at(s,i,k),@Z(0)));
@instantiate first() as branchBound;
law decideOrder(@N n) proves(holds(decide(n>=@N(0))));
@instantiate decideOrder() as nonnegative;
law pair(@Sigma(@N n){@Sized<@Z,n>} p,@Pi(@N k,@Sized<@Z,k> s){@N} f)
 proves(f(fst(p),snd(p)) == fst(p));
@instantiate pair(lambda (@N k,@Sized<@Z,k> xs){size(xs)}) as paired;
law castLength(@N n, @N m,@Sized<@Z,n> s) expects(h : n == m)
 proves(size(down(up(transport(s,m,h),0,1),0,1)) == m);
@instantiate castLength() as sized;
UNIT
"$cppl" --cppl-math "$work/dependent.math" --cppl-emit-evidence="$work/dependent.ev" > "$work/dependent.cpp"
"$recheck" "$work/dependent.ev" > "$work/dependent.replay"
grep -Fq '10 proven assumption-free, 0 proven relative to trusted premises, 0 trusted, 0 rejected of 10 obligations,' "$work/dependent.replay"
sed 's/= x == y;/= x < y;/' "$work/dependent.math" > "$work/bad.math"
reject nonreflexive kernel-rejection
sed 's/= x == y;/= true;/' "$work/dependent.math" > "$work/bad.math"
reject dependent-lift kernel-rejection
grep -Fq successorIndependent "$work/error"
sed 's/h : n == m/h : n != m/' "$work/dependent.math" > "$work/bad.math"
reject bad-transport 'missing index equality'

# SPEC: SCHEMA-013 SCHEMA-014
cat > "$work/models.math" <<'UNIT'
law natCut(@N a) proves(natSub(a,a)==@N(0));
@instantiate natCut() as cutZero;
law natZero(@N a) proves(natDiv(a,@N(0))==@N(0) && natMod(a,@N(0))==a);
@instantiate natZero() as natZeroCase;
law intZero(@Z a) proves(euclidDiv(a,@Z(0))==@Z(0) && euclidMod(a,@Z(0))==a && truncDiv(a,@Z(0))==@Z(0) && truncMod(a,@Z(0))==a);
@instantiate intZero() as intZeroCase;
law member(@Set<@Z> s,@Z a,@Z b) expects(h:contains(s,a),a==b) proves(contains(s,b));
@instantiate member() as replaceElement;
law readMap(@Map<@N,@Z> m,@N a,@Z b) expects(h:contains(m,a),at(m,a,h)==b) proves(at(m,a,h)+@Z(1)==b+@Z(1));
@instantiate readMap() as addAt;
law sign0(@Z z) proves(euclidDiv(@Z(7),@Z(3))==@Z(2) && euclidMod(@Z(7),@Z(3))==@Z(1) && truncDiv(@Z(7),@Z(3))==@Z(2) && truncMod(@Z(7),@Z(3))==@Z(1));
@instantiate sign0() as signs0;
law sign1(@Z z) proves(euclidDiv(-@Z(7),@Z(3))==-@Z(3) && euclidMod(-@Z(7),@Z(3))==@Z(2) && truncDiv(-@Z(7),@Z(3))==-@Z(2) && truncMod(-@Z(7),@Z(3))==-@Z(1));
@instantiate sign1() as signs1;
law sign2(@Z z) proves(euclidDiv(@Z(7),-@Z(3))==-@Z(2) && euclidMod(@Z(7),-@Z(3))==@Z(1) && truncDiv(@Z(7),-@Z(3))==-@Z(2) && truncMod(@Z(7),-@Z(3))==@Z(1));
@instantiate sign2() as signs2;
law sign3(@Z z) proves(euclidDiv(-@Z(7),-@Z(3))==@Z(3) && euclidMod(-@Z(7),-@Z(3))==@Z(2) && truncDiv(-@Z(7),-@Z(3))==@Z(2) && truncMod(-@Z(7),-@Z(3))==-@Z(1));
@instantiate sign3() as signs3;
law sign4(@Z z) proves(euclidDiv(-@Z(6),-@Z(3))==@Z(2) && euclidMod(-@Z(6),-@Z(3))==@Z(0) && truncDiv(-@Z(6),-@Z(3))==@Z(2) && truncMod(-@Z(6),-@Z(3))==@Z(0));
@instantiate sign4() as signs4;
UNIT
"$cppl" --cppl-math "$work/models.math" --cppl-emit-evidence="$work/models.ev" > "$work/models.cpp"
"$recheck" "$work/models.ev" > "$work/models.replay"
grep -Fq '10 proven assumption-free, 0 proven relative to trusted premises, 0 trusted, 0 rejected of 10 obligations,' "$work/models.replay"
sed 's/contains(m,a)/contains(m,@N(0))/' "$work/models.math" > "$work/bad.math"
reject wrong-key 'missing or mismatched membership proof'
sed 's/euclidDiv(-@Z(7),@Z(3))==-@Z(3)/euclidDiv(-@Z(7),@Z(3))==-@Z(2)/' "$work/models.math" > "$work/bad.math"
reject wrong-quotient kernel-rejection
sed 's/natMod(a,@N(0))==a/natMod(a,@N(0))==@N(0)/' "$work/models.math" > "$work/bad.math"
reject wrong-zero-case kernel-rejection
