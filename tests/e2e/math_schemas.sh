#!/usr/bin/env bash
# SPEC: SCHEMA-001 SCHEMA-002 SCHEMA-003 SCHEMA-004 SCHEMA-005 SCHEMA-006 SCHEMA-007 SCHEMA-008
set -euo pipefail
cppl=$1
recheck=$5
mkdir -p "$3"
work=$(mktemp -d "$3/math.XXXXXXXX")
expand=$6
# SPEC: SCHEMA-041 SCHEMA-043 SCHEMA-046 SCHEMA-047
# Check archived import candidates without granting status to their source templates.
check_candidate() {
    local source=$1
    shift
    "$expand" < "$source" > "$work/candidate.cpp" || return 1
    "$cppl" -std=c++20 -fsyntax-only -undef "$work/candidate.cpp" "$@" || return 1
    cat "$work/candidate.cpp"
}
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
check_candidate "$work/good.math" --cppl-emit-evidence="$work/check.ev" \
    --cppl-emit-projection="$work/runtime.cpp" > "$work/concrete.cpp"
test "$(grep -c '^law ' "$work/concrete.cpp")" = 4
grep -Fq 'size(schemaV2) == schemaV1' "$work/concrete.cpp"
awk '!/^#/ && NF {exit 1}' "$work/runtime.cpp"
"$recheck" "$work/check.ev" > "$work/replay"
grep -Fq '5 proven assumption-free, 0 proven relative to trusted premises, 0 trusted, 0 rejected of 5 obligations,' "$work/replay"
for id in neutral_int read_n color_identity identity_int; do
    grep -Fq "law proposition '$id'" "$work/replay"
done
# CONTRACT-024: the read in the second premise of read_n owes its
# bound from the first premise; that obligation is the fifth one.
grep -Fq "PROVEN obligation" "$work/replay"
grep -Eq "^PROVEN obligation [0-9a-f]+: operation has defined behavior 'read_n premise definedness'" "$work/replay"
# Only the concrete identities are checked, even when an instance happens
# to satisfy an otherwise false generalization. Reject duplicate identities.
if grep -Eq "law proposition '(neutral|read|tag|apply)'" "$work/replay"; then exit 1; fi
sed 's/as color_identity/as neutral_int/' "$work/good.math" > "$work/duplicate.math"
if "$expand" < "$work/duplicate.math" > "$work/duplicate.out" 2> "$work/duplicate.err"; then exit 1; fi
grep -Fq 'duplicate declaration' "$work/duplicate.err"
test ! -s "$work/duplicate.out"
# SPEC: SCHEMA-048 SCHEMA-065. A stale kernel identity or a changed
# derivation cannot inherit the original target verdict.
sed 's/cppl-kernel-/cppl-kernel!/' "$work/check.ev" > "$work/stale.ev"
! cmp -s "$work/check.ev" "$work/stale.ev" || exit 1
if "$recheck" "$work/stale.ev" > "$work/stale.log" 2>&1; then exit 1; fi
awk '!edited {edited=sub(/\(refl\)/,"(hyp 99)")} {print}' "$work/check.ev" > "$work/broken.ev"
! cmp -s "$work/check.ev" "$work/broken.ev" || exit 1
if "$recheck" "$work/broken.ev" > "$work/log" 2>&1; then exit 1; fi
grep -Fq REJECTED "$work/log"
reject() {
    if check_candidate "$work/bad.math" --cppl-emit-evidence="$work/$1.ev" \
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
# SPEC: SCHEMA-016 SCHEMA-017 FORALL-002. Preserve the exact rejected specialization of Lean Ne.intro.
printf '%s\n' 'law math_schema_lean_4e652e696e74726f(@Z schemaV0, @Z schemaV1) expects ((((schemaV0 == schemaV1) ==> false))) proves ((schemaV0 != schemaV1));' > "$work/arrow.cpp"
"$cppl" -std=c++20 -fsyntax-only "$work/arrow.cpp" --cppl-emit-evidence="$work/arrow.ev"
"$recheck" "$work/arrow.ev" | grep -F '1 proven assumption-free'
sed 's/==> false/==> true/' "$work/arrow.cpp" > "$work/mutant.cpp"
if "$cppl" -std=c++20 -fsyntax-only "$work/mutant.cpp" 2> "$work/mutant.log"; then exit 1; fi
grep -Fq 'kernel-rejection' "$work/mutant.log"

# SPEC: SCHEMA-009 SCHEMA-010 SCHEMA-011 SCHEMA-012
# SCHEMA-030 SCHEMA-032 SCHEMA-033 SCHEMA-036 SCHEMA-039 SCHEMA-040 SCHEMA-051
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
check_candidate "$work/dependent.math" --cppl-emit-evidence="$work/dependent.ev" > "$work/dependent.cpp"
"$recheck" "$work/dependent.ev" > "$work/dependent.replay"
grep -Fq '13 proven assumption-free, 0 proven relative to trusted premises, 0 trusted, 0 rejected of 13 obligations,' "$work/dependent.replay"
# Each premise that observes a collection owes its definedness.
for id in branchBound paired sized; do
    grep -Fq "operation has defined behavior '$id premise definedness'" "$work/dependent.replay"
done
sed 's/= x == y;/= x < y;/' "$work/dependent.math" > "$work/bad.math"
reject nonreflexive kernel-rejection
sed 's/= x == y;/= true;/' "$work/dependent.math" > "$work/bad.math"
reject dependent-lift kernel-rejection
grep -Fq successorIndependent "$work/error"
sed 's/h : n == m/h : n != m/' "$work/dependent.math" > "$work/bad.math"
reject bad-transport 'missing index equality'

# SCHEMA-011, SCHEMA-068. The typed reader checks the original ordered
# equality before evaluating the destination length, also under a binder.
cat > "$work/lengths.cpp" <<'UNIT'
law shiftedLength(@N n, @N m, @Sized<@Z, n + @N(1)> s)
    expects (h : n + @N(1) == m * @N(2))
    proves (size(transport(s, m * @N(2), h)) == m * @N(2));
law matchLength(@N n, @Seq<@N> t, @Sized<@Z, n + @N(1)> s)
    expects (h : n + @N(1) == size(t))
    proves (size(transport(s, size(t), h)) == size(t));
law nestedLength(@N n, @N m, @N k, @Sized<@Z, n> s)
    expects (h : n == m * @N(2), g : m * @N(2) == k + @N(1))
    proves (size(transport(transport(s, m * @N(2), h), k + @N(1), g)) > k);
law lengthWitness(@N n, @N m, @Sized<@Z, n + @N(1)> s)
    expects (h : n + @N(1) == m * @N(2))
    proves (exists(@N k){k == m * @N(2) && k == size(transport(s, m * @N(2), h))});
UNIT
"$cppl" -std=c++20 -fsyntax-only "$work/lengths.cpp" "--cppl-emit-evidence=$work/lengths.ev"
"$recheck" "$work/lengths.ev" > "$work/lengths.log"
grep -Fq '4 proven assumption-free, 0 proven relative to trusted premises, 0 trusted, 0 rejected of 4 obligations' "$work/lengths.log"
cat > "$work/reordered.cpp" <<'UNIT'
law shiftedLength(@N n, @N m, @Sized<@Z, n + @N(1)> s)
    expects (h : @N(1) + n == m * @N(2))
    proves (size(transport(s, m * @N(2), h)) == m * @N(2));
UNIT
if "$cppl" -std=c++20 -fsyntax-only "$work/reordered.cpp" > "$work/reordered.log" 2>&1; then exit 1; fi
grep -Fq "mismatched transport proof" "$work/reordered.log"
cat > "$work/longer.cpp" <<'UNIT'
law shiftedLength(@N n, @N m, @Sized<@Z, n + @N(1)> s)
    expects (h : n + @N(1) == m * @N(2))
    proves (size(transport(s, m * @N(2), h)) == m * @N(2) + @N(1));
UNIT
if "$cppl" -std=c++20 -fsyntax-only "$work/longer.cpp" > "$work/longer.log" 2>&1; then exit 1; fi
grep -Fq "error [kernel-rejection]: law 'shiftedLength' is not proven" "$work/longer.log"

# SPEC: SCHEMA-013 SCHEMA-014 SCHEMA-027 SCHEMA-037 SCHEMA-038 SCHEMA-044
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
check_candidate "$work/models.math" --cppl-emit-evidence="$work/models.ev" > "$work/models.cpp"
"$recheck" "$work/models.ev" > "$work/models.replay"
grep -Fq '11 proven assumption-free, 0 proven relative to trusted premises, 0 trusted, 0 rejected of 11 obligations,' "$work/models.replay"
grep -Fq "operation has defined behavior 'addAt premise definedness'" "$work/models.replay"
sed 's/contains(m,a)/contains(m,@N(0))/' "$work/models.math" > "$work/bad.math"
reject wrong-key 'missing or mismatched membership proof'
sed 's/euclidDiv(-@Z(7),@Z(3))==-@Z(3)/euclidDiv(-@Z(7),@Z(3))==-@Z(2)/' "$work/models.math" > "$work/bad.math"
reject wrong-quotient kernel-rejection
sed 's/natMod(a,@N(0))==a/natMod(a,@N(0))==@N(0)/' "$work/models.math" > "$work/bad.math"
reject wrong-zero-case kernel-rejection

# SPEC: FORALL-003, SCHEMA-001, SCHEMA-015, SCHEMA-066, SCHEMA-068, SCHEMA-069
# SCHEMA-029 SCHEMA-035. Check logical and comparison results alongside ordinary C++.
cat > "$work/general.cpp" <<'UNIT'
law equality_preserved(@Type T, @Type U, @Fn<T,U> f, T x, T y)
    expects (x == y)
    proves (f(x) == f(y));
law compose(@Type T, @Type U, @Type V, @Fn<T,U> f, @Fn<U,V> g, T x, T y)
    expects (x == y)
    proves (g(f(x)) == g(f(y)));
law finite_bound(@N n, @Fin<n> i) proves(value(i) < n);
law same(@Type T, T x) proves (x == x);
law eqv(@Z a, @Z b) proves ((a == b) <==> (b == a));
law eqvChain(bool a, bool b) proves ((a && b) ==> (b && a));
law right(bool a, bool b) proves (a ==> b ==> a);
law demo(bool flag, @N x, @N y) expects ((((x <= y) ==> flag)) && ((flag == false))) proves ((y + @N(1)) <= x);
struct Holder { int value; };
bool normal(Holder *p) {return p->value != 0;}
UNIT
"$cppl" -std=c++20 -fsyntax-only "$work/general.cpp" --cppl-emit-evidence="$work/general.ev" \
    --cppl-emit-projection="$work/native.cpp"
"$recheck" "$work/general.ev" > "$work/general.replay"
grep -Fq '8 proven assumption-free, 0 proven relative to trusted premises, 0 trusted, 0 rejected of 8 obligations,' "$work/general.replay"
grep -Fq 'p->value' "$work/native.cpp"
if grep -Eq 'equality_preserved|schemaV|@Type|@Fn' "$work/native.cpp"; then exit 1; fi

reject_source() {
    local name=$1 reason=$2
    cat > "$work/$name.cpp"
    if "$cppl" -std=c++20 -fsyntax-only "$work/$name.cpp" --cppl-emit-evidence="$work/$name.ev" \
        > "$work/$name.out" 2> "$work/$name.log"; then exit 1; fi
    grep -Fq "$reason" "$work/$name.log"
    test ! -s "$work/$name.ev"
}
reject_source monotonic kernel-rejection <<'UNIT'
law increment_monotonic(@Z a, @Z b)
    expects (a <= b) proves (a + @Z(1) <= b + @Z(1));
law monotonic(@Fn<@Z,@Z> f, @Z a, @Z b)
    expects (a <= b) proves (f(a) <= f(b));
UNIT
reject_source identity kernel-rejection <<'UNIT'
law identity(@Type T, @Fn<T,T> f, T x) proves (f(x) == x);
UNIT
reject_source distinct 'different types' <<'UNIT'
law bad(@Type A, @Type B, A x, B y) proves (x == y);
UNIT
reject_source arithmetic 'numeric' <<'UNIT'
law bad(@Type T, T x) proves (x + x == x);
UNIT
reject_source hidden 'quantified parametric' <<'UNIT'
law bad(@Type T, @Fn<T,T> f) proves (forall (T x) { f(x) == x });
UNIT
reject_source broken_arrow kernel-rejection <<'UNIT'
law bad(bool a, bool b) proves (a ==> b);
UNIT
reject_source broken_equivalence kernel-rejection <<'UNIT'
law bad(bool a) proves (a <==> false);
UNIT
reject_source instance 'error' <<'UNIT'
law impossible(@Type T, @Fn<T,T> f, T x) proves (f(x)==x);
@instantiate impossible(@Z,lambda (@Z y){y}) as okay;
UNIT

# SPEC: SCHEMA-064 SCHEMA-067. Infer a change of sort and check an explicit permutation.
cat > "$work/uses.cpp" <<'UNIT'
law equality_preserved(@Type T, @Type U, @Fn<T,U> f, T x, T y)
    expects (x == y)
    proves (f(x) == f(y));
law equality_endomorphism(@Type X, @Fn<X,X> g, X a, X b)
    expects (a == b) proves (g(a) == g(b))
{ exact equality_preserved; }
law equality_int(@Fn<@Z,@Z> f, @Z a, @Z b)
    expects (a == b) proves (f(a) == f(b))
{ exact equality_preserved; }
law equality_reordered(@Type A, @Type B, @Fn<A,B> op, A v, A u)
    expects (u == v) proves (op(u) == op(v))
{ exact equality_preserved(op,u,v); }
UNIT
"$cppl" -std=c++20 -fsyntax-only "$work/uses.cpp" --cppl-emit-evidence="$work/uses.ev"
"$recheck" "$work/uses.ev" > "$work/uses.replay"
grep -Fq '4 proven assumption-free, 0 proven relative to trusted premises, 0 trusted, 0 rejected of 4 obligations,' "$work/uses.replay"
grep -Fq '(forall_elim ' "$work/uses.ev"
reject_source inconsistent 'incompatible parametric Law application' <<'UNIT'
law base(@Type T, @Fn<T,T> f, T x, T y)
    expects (x==y) proves (f(x)==f(y));
law bad(@Type A, @Type B, @Fn<A,B> g, A x, A y)
    expects (x==y) proves (g(x)==g(y)) { exact base; }
UNIT
reject_source swapped 'incompatible parametric Law application' <<'UNIT'
law base(@Type T, @Fn<T,T> f, T x, T y)
    expects (x==y) proves (f(x)==f(y));
law bad(@Type A, @Fn<A,A> g, A x, A y)
    expects (x==y) proves (g(x)==g(y)) { exact base(x,g,y); }
UNIT
reject_source unbound 'bound parametric argument' <<'UNIT'
law base(@Type T, T x) proves (x==x);
law bad(@Type T, T x) proves (x==x) { exact base(unknown); }
UNIT
reject_source forward 'incompatible parametric Law application' <<'UNIT'
law before(@Type T, T x) proves(x==x) { exact after; }
law after(@Type T, T x) proves(x==x);
UNIT
reject_source logical_sort 'the automatic case split decides no @Prop parameter' <<'UNIT'
law undecided(@Prop P) proves (P || !P);
UNIT
reject_source reserved_sort 'non-trusted' <<'UNIT'
trusted law bad(@Type T, T x) proves (x==x);
UNIT
reject_source bad_result 'error' <<'UNIT'
law base(@Type T, T x, T y) expects (x==y) proves (y==x);
law bad(@Type T, T x, T y) proves (y==x) { exact base(x,y); }
UNIT

# SPEC: SCHEMA-002, SCHEMA-004 through SCHEMA-007, SCHEMA-012, SCHEMA-014
# Check side Laws and erasure in the same TU as ordinary C++.
cat > "$work/helpers.cpp" <<'UNIT'
int before_math() { return 42; }
const char* plain = "@inductive NotADeclaration { Nope; }";
@def keep(@Type A, A n) : A = n;
law keep_ok(@Type T, T v) proves (keep(T,v) == v);
int between_math() { return 0; }
@def runOp(@Type T, @Fn<T,T> f, T v) : T = f(v);
law run_congruence(@Type A, @Fn<A,A> g, A x, A y)
    expects (x==y) proves (runOp(A,g,x)==g(y));
law transfer(@Type T, T x, T y) expects(x==y) proves(y==x);
law int_transfer(@Z a, @Z b) expects(a==b) proves(b==a) { exact transfer(a,b); }
@structure Ops(@Type T) { @Fn<T,T> next; T zero; }
law dict_congruence(@Type A, @Instance<Ops<A>> m, A x)
  expects(x == m.zero) proves(m.next(x) == m.next(m.zero));
@inductive Color { Red; Blue; }
law tag(Color c) proves (match (c){ Red => Red, Blue => Blue } == c);
@quotient Q(@Z x,@Z y) = x == y;
@lift successor(Q x) : @Z = x + @Z(1);
law congruent(Q x,Q y) expects(x==y) proves(successor(x)==successor(y));
law cut(@N a) proves(natSub(a,a)==@N(0));
law read(@N i, @Seq<@Z> s)
    expects (h : i < size(s), at(s,i,h) == @Z(0))
    proves (at(s,i,h) == @Z(0));
int after_math() { return before_math() + between_math(); }
UNIT
"$cppl" -std=c++20 -fsyntax-only "$work/helpers.cpp" --cppl-emit-evidence="$work/helpers.ev" \
    --cppl-emit-projection="$work/helpers.native.cpp"
"$recheck" "$work/helpers.ev" > "$work/helpers.replay"
grep -Fq '13 proven assumption-free, 0 proven relative to trusted premises, 0 trusted, 0 rejected of 13 obligations,' "$work/helpers.replay"
for id in keep_ok run_congruence transfer int_transfer dict_congruence tag QReflexive QSymmetric QTransitive successorIndependent congruent cut read; do
    grep -Fq "law proposition '$id'" "$work/helpers.replay"
done
for id in before_math between_math after_math NotADeclaration; do
    grep -Fq "$id" "$work/helpers.native.cpp"
done
if grep -Eq 'schemaV|@def|@structure|@quotient|@lift|@Type|@inductive Color|@Fn' "$work/helpers.native.cpp"; then exit 1; fi
reject_source bad_lift kernel-rejection <<'UNIT'
@quotient Q(@Z x,@Z y) = true;
@lift representative(Q x) : @Z = x;
law use_lift(Q x) proves(representative(x) == representative(x));
UNIT
reject_source bad_equivalence kernel-rejection <<'UNIT'
@quotient Q(@Z x,@Z y) = x < y;
law use_relation(Q x,Q y) expects(x==y) proves(x==y);
UNIT
reject_source incomplete 'duplicate match arm' <<'UNIT'
@inductive Color { Red; Blue; }
law tag(Color c) proves (match (c){ Red => Red, Red => Blue } == c);
UNIT
reject_source wrong_dict kernel-rejection <<'UNIT'
@structure Ops(@Type T) { @Fn<T,T> next; T zero; }
law bad(@Type A, @Instance<Ops<A>> m) proves(m.next(m.zero) == m.zero);
UNIT
reject_source untyped_def 'numeric' <<'UNIT'
@def twice(@Type T, T x) : T = x + x;
law concrete(@Z x) proves (twice(@Z,x) == x + x);
UNIT
reject_source wrong_graph 'incompatible function argument' <<'UNIT'
@def runOp(@Type T, @Fn<T,T> f, T v) : T = f(v);
law bad(@Type A, @Type B, @Fn<A,B> g, A x) proves (runOp(A,g,x)==x);
UNIT
# SPEC: SCHEMA-018 SCHEMA-045. A recursive call provides no proof of descent.
reject_source recursive 'recursive reference' <<'UNIT'
@def loop(@Z x) : @Z = loop(x);
law bad(@Z y) proves(loop(y)==y);
UNIT
reject_source wrong_guard 'mismatched index proof' <<'UNIT'
law read(@N i, @N j, @Seq<@Z> s)
    expects (h : i < size(s)) proves (at(s,j,h) == at(s,j,h));
UNIT
reject_source partial_model kernel-rejection <<'UNIT'
law bad(@N x) proves(natMod(x,@N(0)) == @N(0));
UNIT

# SCHEMA-029 CXXTYPE-016. Compare collections by their formal relation.
cat > "$work/collections.cpp" <<'UNIT'
law seq_sym(@Seq<@Z> s,@Seq<@Z> t) expects(s==t) proves(t==s);
law set_sym(@Set<@N> a,@Set<@N> b) expects(a==b) proves(b==a);
law map_sym(@Map<@N,@Z> a,@Map<@N,@Z> b) expects(a==b) proves(b==a);
law sized_sym(@N n,@Sized<@Z,n> s,@Sized<@Z,n> t)
    expects(heq(s,t)) proves(heq(t,s));
law observe(@Set<@N> a,@Set<@N> b,@N i) expects(a==b && contains(a,i)) proves(contains(b,i));
UNIT
"$cppl" -std=c++20 -fsyntax-only "$work/collections.cpp" --cppl-emit-evidence="$work/collections.ev"
"$recheck" "$work/collections.ev" > "$work/collections.replay"
grep -Fq '5 proven assumption-free, 0 proven relative to trusted premises, 0 trusted, 0 rejected of 5 obligations,' "$work/collections.replay"

# These are refusals of invalid model reductions. A kernel rejection here
# does not establish a model of the unsupported source theory.
# SCHEMA-034 SCHEMA-056. size(s) is outside the half-open index range.
reject_source end_lookup kernel-rejection <<'UNIT'
law bad(@Seq<@Z> s) proves(at(s,size(s)) == at(s,size(s)));
UNIT
# SCHEMA-054. The left projection is associative with a right identity at
# every value. It has no left identity on the integers.
reject_source one_sided_identity kernel-rejection <<'UNIT'
@def left(@Z x,@Z y) : @Z = x;
law bad(@Z e,@Z x) expects (left(x,e)==x) proves (left(e,x)==x);
UNIT
# SCHEMA-055. Comparing lengths is a preorder on sequences. Two different
# singleton sequences are a counterexample to antisymmetry.
reject_source preorder kernel-rejection <<'UNIT'
law bad(@Seq<@Z> s,@Seq<@Z> t)
    expects (size(s)<=size(t) && size(t)<=size(s)) proves (s==t);
UNIT
# SCHEMA-057. Left and right folds of subtraction with seed zero differ
# already for the list [1,2].
reject_source reversed_fold kernel-rejection <<'UNIT'
law bad(@Z x,@Z y) proves (((@Z(0)-x)-y) == (x-(y-@Z(0))));
UNIT
# SCHEMA-058. A half-open product of copies of x over [a,a) has no
# factors. Including the right endpoint incorrectly multiplies by x.
reject_source extra_endpoint kernel-rejection <<'UNIT'
law bad(@N a,@Z x) proves (((a<a) ? x : @Z(1)) == ((a<=a) ? x : @Z(1)));
UNIT
# SCHEMA-059. Truncating -1/2 to zero cannot implement sign extension.
reject_source signed_shift kernel-rejection <<'UNIT'
law bad(@Z n) expects (n == -@Z(1)) proves (truncDiv(n,@Z(2)) == -@Z(1));
UNIT
# SCHEMA-060. The observed points do not cover the whole predicate domain.
reject_source sampled_equality kernel-rejection <<'UNIT'
law bad(@Set<@N> a,@Set<@N> b,@N i)
    expects (contains(a,i) && contains(b,i)) proves (a==b);
UNIT
# SCHEMA-049 SCHEMA-061. There is no implicit numeric structure on an
# arbitrary carrier. A bound on a singleton does not establish leastness.
reject_source unmodeled_field 'numeric' <<'UNIT'
law bad(@Type R, R x, R y) proves (x*y == y*x);
UNIT
reject_source upper_bound kernel-rejection <<'UNIT'
law bad(@Z x,@Z u,@Z v) expects (x<=u && x<=v) proves (u<=v);
UNIT
# SCHEMA-062. An open set containing x gives no neighborhood conclusion
# about a candidate set without the inclusion hypothesis.
reject_source missing_inclusion kernel-rejection <<'UNIT'
law bad(@Set<@N> openSet,@Set<@N> candidate,@N x)
    expects (contains(openSet,x)) proves (contains(candidate,x));
UNIT
# SCHEMA-063. A successor step for P(n) = n > 0 cannot establish the base.
reject_source no_base kernel-rejection <<'UNIT'
law bad(@N n) expects ((n>@N(0)) ==> (n+@N(1)>@N(0))) proves (n>@N(0));
UNIT
