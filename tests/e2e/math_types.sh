#!/usr/bin/env bash
# SPEC: SCHEMA-010 SCHEMA-012 SCHEMA-026 SCHEMA-029 SCHEMA-031 SCHEMA-068
# Mathematical types, conversions and inference: each Law is checked from
# source to independent replay, and each refusal names its cause.
set -euo pipefail
cppl=$1
recheck=$5
mkdir -p "$3"
cd "$(mktemp -d "$3/types.XXXXXXXX")"

accept() {
    local name=$1 count=$2
    cat > "$name.cpp"
    "$cppl" -std=c++20 -fsyntax-only "$name.cpp" --cppl-emit-evidence="$name.ev" \
        --cppl-emit-projection="$name.ii"
    "$recheck" "$name.ev" > "$name.log"
    grep -Fq "$count proven assumption-free, 0 proven relative to trusted premises, 0 trusted, 0 rejected of $count obligations," "$name.log"
    if grep -Eq '@Fin|@Fn|value\(' "$name.ii"; then exit 1; fi
}

refuse() {
    local name=$1 reason=$2
    cat > "$name.cpp"
    if "$cppl" -std=c++20 -fsyntax-only "$name.cpp" --cppl-emit-evidence="$name.ev" > "$name.out" 2> "$name.err"; then
        exit 1
    fi
    grep -Fq "$reason" "$name.err"
    test ! -s "$name.ev"
}

# SCHEMA-010, SCHEMA-026. An observation of the bound index under an
# existential is any value of its type: a property true of every such value
# is witnessed by any index of a nonempty domain, finite or natural.
accept dependent 5 <<'CPP'
law single(@Fn<@Fin<@N(1)>,@N> f) proves(exists(@Fin<@N(1)> i){f(i) == f(i)});
law bounded(@N n,@Fn<@Fin<n>,@N> f) expects(@N(0) < n) proves(exists(@Fin<n> i){f(i) <= f(i)});
law natural(@Fn<@N,@N> f,@Fn<@N,@N> g) proves(exists(@N i){f(i) + g(i) == g(i) + f(i)});
law shared(@N n,@Fn<@Fin<n>,@N,@Z> f,@N k) expects(@N(0) < n)
    proves(exists(@Fin<n> i){f(i,k) - f(i,k) == @Z(0)});
law indexed(@N n,@Fn<@Fin<n>,@Fin<n>> g) expects(@N(0) < n) proves(exists(@Fin<n> i){value(g(i)) < n});
CPP

# SCHEMA-029. Congruence with an earlier call of the same function at an
# equal argument supplies the value of the dependent call.
accept congruent 2 <<'CPP'
law atIndex(@N n,@Fn<@Fin<n>,@N> f,@Fin<n> j) expects(f(j) == @N(7)) proves(exists(@Fin<n> i){f(i) == @N(7)});
law atPair(@N n,@Fn<@Fin<n>,@N,@N> g,@Fin<n> j) expects(g(j,@N(3)) == @N(5))
    proves(exists(@Fin<n> i){g(i,@N(3)) == @N(5)});
CPP

# Nothing is known about a dependent call except its type and congruence.
refuse strict kernel-rejection <<'CPP'
law strict(@Fn<@Fin<@N(1)>,@N> f) proves(exists(@Fin<@N(1)> i){f(i) < f(i)});
CPP
refuse unconstrained kernel-rejection <<'CPP'
law unconstrained(@N n,@Fn<@Fin<n>,@N> f) expects(@N(0) < n) proves(exists(@Fin<n> i){f(i) == @N(7)});
CPP
refuse distinct kernel-rejection <<'CPP'
law distinct(@Fn<@N,@N> f,@Fn<@N,@N> g) proves(exists(@N i){f(i) == g(i)});
CPP
refuse otherArgument kernel-rejection <<'CPP'
law otherArgument(@N n,@Fn<@Fin<n>,@N,@N> g,@Fin<n> j) expects(g(j,@N(3)) == @N(5))
    proves(exists(@Fin<n> i){g(i,@N(4)) == @N(5)});
CPP
refuse otherValue kernel-rejection <<'CPP'
law otherValue(@N n,@Fn<@Fin<n>,@N> f,@Fin<n> j) expects(f(j) == @N(7)) proves(exists(@Fin<n> i){f(i) == @N(8)});
CPP
# An empty domain supplies no witness, whatever the property.
refuse empty kernel-rejection <<'CPP'
law empty(@Fn<@Fin<@N(0)>,@N> f) proves(exists(@Fin<@N(0)> i){f(i) == f(i)});
CPP
refuse openBound kernel-rejection <<'CPP'
law openBound(@N n,@Fn<@Fin<n>,@N> f) proves(exists(@Fin<n> i){f(i) == f(i)});
CPP

# SCHEMA-012, SCHEMA-029, SCHEMA-031. A Law over a quotient may bind
# functions over unrestricted scalars. Each call is one observation, related
# to the other calls of the same function only by congruence.
quotient='@quotient Same(@Z x,@Z y) = x == y;
@lift shifted(Same x) : @Z = x + @Z(1);'
accept quotientCalls 8 <<CPP
$quotient
law sameCall(Same a,Same b,@Fn<@Z,@Z> f) expects(a == b) proves(f(shifted(a)) == f(shifted(b)));
law twoArguments(Same a,@Fn<@Z,@N,@Z> g,@N k) proves(g(shifted(a),k) == g(shifted(a),k));
law nested(Same a,Same b,@Fn<@Z,@Z> f) expects(a == b) proves(f(f(shifted(a))) == f(f(shifted(b))));
law reused(Same c,Same d,@Fn<@Z,@Z> h) expects(c == d) proves(h(shifted(c)) == h(shifted(d)))
{ exact sameCall(c,d,h); }
CPP
grep -Fq '(call 0 (ref 2)' quotientCalls.ev
# TU-004. An importing unit restates the Laws and replays the imported proofs.
"$cppl" -std=c++20 -c quotientCalls.cpp -o quotientCalls.o --cppl-emit-interface=quotientCalls.cppli
cp quotientCalls.cpp consumer.cpp
"$cppl" -std=c++20 -fsyntax-only consumer.cpp --cppl-import-interface=quotientCalls.cppli \
    --cppl-emit-evidence=consumer.ev
"$recheck" consumer.ev | { grep -Fq '8 proven assumption-free, 0 proven relative to trusted premises, 0 trusted, 0 rejected' && cat > /dev/null; }
grep -Fq 'typed Law imported from' consumer.ev
refuse quotientUnrelated kernel-rejection <<CPP
$quotient
law unrelated(Same a,Same b,@Fn<@Z,@Z> f) proves(f(shifted(a)) == f(shifted(b)));
CPP
refuse quotientOtherFunction kernel-rejection <<CPP
$quotient
law otherFunction(Same a,@Fn<@Z,@Z> f,@Fn<@Z,@Z> g) proves(f(shifted(a)) == g(shifted(a)));
CPP
refuse quotientOtherArgument kernel-rejection <<CPP
$quotient
law otherArgument(Same a,@Fn<@Z,@N,@Z> g,@N k,@N m) proves(g(shifted(a),k) == g(shifted(a),m));
CPP
refuse quotientArgumentType 'function argument type mismatch' <<CPP
$quotient
law natural(Same a,@Fn<@N,@Z> f) proves(f(shifted(a)) == f(shifted(a)));
CPP
refuse quotientFunctionDomain 'a function parameter of a quotient Law maps bool, @N or @Z to one of them' <<CPP
$quotient
law overQuotient(Same a,@Fn<Same,@Z> f) proves(shifted(a) == shifted(a));
CPP
refuse quotientSequence 'a quotient Law binds bool, @N, @Z, earlier quotients and functions over bool, @N and @Z' <<CPP
$quotient
law sequence(Same a,@Seq<@Z> s) proves(shifted(a) == shifted(a));
CPP
# SCHEMA-086. A quotient over functions is a typed quotient: its three
# equivalence claims and the lift's independence claim are Laws of the unit.
accept quotientOverFunctions 5 <<'CPP'
@quotient Functions(@Fn<@Z,@Z> x,@Fn<@Z,@Z> y) = true;
@lift zero(Functions x) : @Z = @Z(0);
law constant(Functions a) proves(zero(a) == zero(a));
CPP

# SCHEMA-029. Equal arguments give equal results at a rigid type too:
# below another application, at either end of a chain of equations, and
# with the type argument inferred from the function or given explicitly.
accept rigidCongruence 6 <<'CPP'
law twice(@Type T,@Fn<T,T> f,T x) expects(f(x) == x) proves(f(f(x)) == x);
law deep(@Type T,@Fn<T,T> f,T x,T y) expects(x == y) proves(f(f(x)) == f(f(y)));
law ends(@Type T,@Fn<T,T> f,T x,T y) expects(f(x) == y) proves(f(f(x)) == f(y));
law binary(@Type T,@Fn<T,T,T> g,T x,T y,T z) expects(x == y) proves(g(g(x,z),z) == g(g(y,z),z));
law inferred(@Fn<@Z,@Z> h,@Z a) expects(h(a) == a) proves(h(h(a)) == a) { exact twice(h,a); }
law explicit(@Fn<@Z,@Z> h,@Z a) expects(h(a) == a) proves(h(h(a)) == a) { exact twice(@Z,h,a); }
CPP
# The converse, another function and an unrelated argument prove nothing.
refuse injective kernel-rejection <<'CPP'
law injective(@Type T,@Fn<T,T> f,T x,T y) expects(f(x) == f(y)) proves(x == y);
CPP
refuse otherHead kernel-rejection <<'CPP'
law otherHead(@Type T,@Fn<T,T> f,@Fn<T,T> g,T x,T y) expects(x == y) proves(f(x) == g(y));
CPP
refuse reversedEnd kernel-rejection <<'CPP'
law reversedEnd(@Type T,@Fn<T,T> f,T x,T y) expects(f(x) == y) proves(f(y) == x);
CPP
refuse otherSlot kernel-rejection <<'CPP'
law otherSlot(@Type T,@Fn<T,T,T> g,T x,T y,T z) expects(x == y) proves(g(x,z) == g(z,y));
CPP
refuse mixedInference 'incompatible parametric Law application' <<'CPP'
law twice(@Type T,@Fn<T,T> f,T x) expects(f(x) == x) proves(f(f(x)) == x);
law mixed(@Fn<@Z,@Z> g,@N y) expects(g(toInt(y)) == toInt(y)) proves(g(g(toInt(y))) == toInt(y)) { exact twice(g,y); }
CPP

# SCHEMA-027. `@Z(e)` of a natural is the embedding `toInt(e)`, with
# the same node and certificate; `@Z(e)` of an integer and `@N(e)` of a
# natural are `e`. Conversions apply in Laws, quotient relations and lifts.
accept conversions 9 <<'CPP'
law embed(@N n) proves(@Z(n) == toInt(n));
law sum(@N a,@N b) proves(@Z(a + b) == toInt(a) + toInt(b));
law naturalIdentity(@N a,@N b) proves(@N(natDiv(a,b)) == natDiv(a,b));
law integerIdentity(@Z a,@Z b) proves(@Z(euclidMod(a,b)) == euclidMod(a,b));
@quotient Parity(@N x,@N y) = euclidMod(@Z(x),@Z(2)) == euclidMod(@Z(y),@Z(2));
@lift widened(Parity x) : @Z = euclidMod(@Z(x),@Z(2));
law parity(Parity a,Parity b) expects(a == b) proves(widened(a) == widened(b));
CPP
printf '%s\n' 'law embed(@N n) proves(toInt(n) == toInt(n));' > spelled.cpp
printf '%s\n' 'law embed(@N n) proves(@Z(n) == toInt(n));' > converted.cpp
"$cppl" -std=c++20 -fsyntax-only spelled.cpp --cppl-emit-evidence=spelled.ev
"$cppl" -std=c++20 -fsyntax-only converted.cpp --cppl-emit-evidence=converted.ev
grep -o -e '(scalar [^:]*' -e 'typed:scalar:[0-9a-f]*' converted.ev > converted.node
grep -Fq '(eq 0 (toInt 0 (ref 0)) (toInt 0 (ref 0)))' converted.node
grep -o -e '(scalar [^:]*' -e 'typed:scalar:[0-9a-f]*' spelled.ev | cmp - converted.node
# A conversion needs a value of @N or @Z; a quotient value is no scalar, and
# the partial `@N(e)` of an integer owes a bound a scalar certificate cannot
# carry (SCHEMA-032).
refuse convertBoolean "'@Z(e)' converts a value of @N or @Z" <<'CPP'
law boolean(bool b,@N n) proves(@Z(b) == toInt(n));
CPP
refuse convertQuotient "'@Z(e)' converts a value of @N or @Z" <<CPP
$quotient
law raw(Same a) proves(@Z(a) == shifted(a));
CPP
refuse convertPartial "'@N(e)' of an integer owes '@Z(0) <= e' (SCHEMA-032)" <<'CPP'
@quotient Same(@Z x,@Z y) = x == y;
@lift lowered(Same x) : @N = @N(x);
CPP
# A refusal names the construct, also one without a spelling of its own.
refuse unnamedConstruct 'expected scalar expression at the index expression' <<'CPP'
@quotient Indexed(@Z x,@Z y) = x[@N(0)] == y;
CPP
if grep -Fq "at ''" unnamedConstruct.err; then exit 1; fi
# GRAMMAR 3.1, 50. `->` is no token of a mathematical unit; implication is
# written `==>`.
refuse legacyArrow "expected name before '>'" <<'CPP'
law legacy(@N a,@N b) proves(natDiv(a,b) == natDiv(a,b) -> true);
CPP

# SCHEMA-032, SCHEMA-068. In the scalar reading a choice selects by its
# decided guard, also where the lambda of a definition introduces it, and a
# universal premise is assumed through its instances.
accept observedChoice 4 <<'CPP'
@def upper(@Fn<@Z,@Z,@Prop> r,@Fn<@Z,@Z,@Z> j) : @Prop = forall(@Z a,@Z b){r(a,j(a,b)) && r(b,j(a,b))};
@def least(@Fn<@Z,@Z,@Prop> r,@Fn<@Z,@Z,@Z> j) : @Prop = forall(@Z a,@Z b,@Z c){r(a,c) && r(b,c) ==> r(j(a,b),c)};
law maxUpper() proves(upper(lambda(@Z a,@Z b){a <= b},lambda(@Z a,@Z b){branch(a <= b,h,b,a)}));
law minLeast() proves(least(lambda(@Z a,@Z b){b <= a},lambda(@Z a,@Z b){a <= b ? a : b}));
law successor(@Fn<@Z,@Z> f,@Z a) expects(d : forall(@Z x){f(x) == x + @Z(1)}) proves(a < f(a));
law clamped(@Fn<@Z,@Z> f,@Z a,@Z b) expects(d : forall(@Z x){f(x) == (x <= @Z(0) ? @Z(0) : x)},p : a <= b)
    proves(f(a) <= f(b));
CPP
# The arm that the guard does not select proves nothing, an assumed
# universal gives only its instances, and a required universal is never
# weakened.
refuse otherArm kernel-rejection <<'CPP'
@def right(@Fn<@Z,@Z,@Z> j) : @Prop = forall(@Z a,@Z b){j(a,b) == b};
law otherArm() proves(right(lambda(@Z a,@Z b){a <= b ? b : a}));
CPP
refuse instanceOnly kernel-rejection <<'CPP'
law instanceOnly(@Fn<@Z,@Z> f,@Z a) expects(d : forall(@Z x){f(x) == x + @Z(1)}) proves(f(a) == a);
CPP
refuse requiredUniversal kernel-rejection <<'CPP'
law requiredUniversal(@Fn<@Z,@Z> f,@Z a) expects(d : forall(@Z x){f(x) == x + @Z(1)})
    proves(f(a) < a || forall(@Z y){f(y) < y});
CPP

# SCHEMA-028, SCHEMA-031. A set over a rigid type keeps the level of its
# element type; membership in it is a proposition, and a guard decides it
# only under the reflected equality of the element type.
accept rigidSets 7 <<'CPP'
@def sub(@Type T,@Set<T> a,@Set<T> b) : @Prop = forall(T k){contains(a,k) ==> contains(b,k)};
law subTrans(@Type T,@Set<T> a,@Set<T> b,@Set<T> c) expects(p : sub(T,a,b),q : sub(T,b,c)) proves(sub(T,a,c));
law subRefl(@Type T,@Set<T> a) proves(sub(T,a,a));
law member(@Type T,@Set<T> a,@Set<T> b,T x) expects(p : sub(T,a,b),m : contains(a,x)) proves(contains(b,x));
law same(@Type T,@Set<T> a,@Set<T> b) expects(p : a == b) proves(sub(T,a,b));
law levels(@Level u,@Type<u+1> U,@Set<U> s) proves(s == s);
law integers(@Set<@Z> a,@Set<@Z> b) expects(p : sub(@Z,a,b)) proves(sub(@Z,a,b)) { exact subTrans(@Z,a,a,b); }
law decided(@Type T,@Fn<T,T,bool> d,@Set<T> s,T x) expects(r : forall(T p,T q){holds(d(p,q)) <==> (p == q)})
    proves((contains(s,x) ? @N(1) : @N(0)) <= @N(1));
CPP
refuse rigidConverse kernel-rejection <<'CPP'
@def sub(@Type T,@Set<T> a,@Set<T> b) : @Prop = forall(T k){contains(a,k) ==> contains(b,k)};
law converse(@Type T,@Set<T> a,@Set<T> b) expects(p : sub(T,a,b)) proves(sub(T,b,a));
CPP
refuse rigidGuard 'missing reflected key equality' <<'CPP'
law guarded(@Type T,@Set<T> s,T x) proves((contains(s,x) ? @N(1) : @N(0)) <= @N(1));
CPP
refuse rigidLevel 'incompatible parametric Law application' <<'CPP'
law base(@Type T,T x) proves(x == x);
law up(@Level u,@Type<u+1> U,@Set<U> s) proves(s == s) { exact base(@Set<U>,s); }
CPP
