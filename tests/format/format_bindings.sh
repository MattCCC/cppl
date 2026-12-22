#!/usr/bin/env bash
# SPEC: PROOF-012 PROOF-018 PROOF-019 SCHEMA-077 SCHEMA-078
# SPEC: SCHEMA-079 SCHEMA-080 SCHEMA-082 SCHEMA-083 SCHEMA-084
# Formatting `let` keeps its meaning. The four forms (`let h : P = e;`,
# `let h : P = { ... }`, `let h = e;`, `let s : D = init;`) in concrete
# proofs and in bodies of mathematical Laws are written out of layout,
# formatted, and must come back to the canonical bytes, recheck to the same
# evidence in every standard (only source positions and the identities
# derived from them may move), keep every comment, and stay fixed under a
# second pass. So must the other statements of a mathematical Law's body,
# with bindings in their arms.
set -euo pipefail

CPPL="$1"
FIXTURES="$2"
WORK="$3"
RECHECK="$5"
CPPL_FORMAT="$6"
mkdir -p "$WORK"
run=$(mktemp -d "$WORK/format-bindings.XXXXXX")
cd "$run"

fail() {
    echo "$1" >&2
    if [ -n "${2:-}" ]; then cat "$2" >&2; fi
    exit 1
}

# What follows the layout in evidence: an obligation's identity, its
# `(at FILE LINE COLUMN)` and the line a loop's obligations name it by.
normalize() {
    sed -e 's/(obligation [0-9]*:[0-9a-f]* /(obligation /' \
        -e 's/(at [0-9]*:[^ ]* [0-9]* [0-9]*)/(at)/g' \
        -e 's/[0-9]*:\([^ ()]* loop\) at line [0-9]* /\1 at line /g' "$1"
}

# evidence NAME STD TAG: NAME.cpp checks in STD, its evidence rechecks with no
# obligation rejected, and its normalized evidence and recheck summary are kept.
evidence() {
    local name=$1 std=$2 tag=$3
    "$CPPL" -std="$std" -fsyntax-only "$name.cpp" --cppl-emit-evidence="$name.$tag.$std.ev" \
        > "$name.$tag.$std.log" 2>&1 || fail "$name ($tag) was refused in $std" "$name.$tag.$std.log"
    "$RECHECK" "$name.$tag.$std.ev" > "$name.$tag.$std.report" 2>&1 \
        || fail "$name ($tag) did not recheck in $std" "$name.$tag.$std.report"
    grep -Eq ', 0 rejected of [1-9][0-9]* obligations' "$name.$tag.$std.report" \
        || fail "$name ($tag): an obligation was rejected in $std" "$name.$tag.$std.report"
    grep -E ' rejected of [0-9]+ obligations' "$name.$tag.$std.report" > "$name.$tag.$std.summary"
    normalize "$name.$tag.$std.ev" > "$name.$tag.$std.norm"
}

# roundtrip NAME [CANONICAL]: NAME.cpp is out of layout; formatting it keeps
# its evidence in every standard, gives CANONICAL byte for byte when given,
# and a second pass changes nothing.
roundtrip() {
    local name=$1 canonical=${2:-} std
    if "$CPPL_FORMAT" --check "$name.cpp" > /dev/null 2>&1; then
        fail "$name is already canonical, so formatting it tests nothing"
    fi
    for std in c++17 c++20 c++23; do
        evidence "$name" "$std" before
    done
    cp "$name.cpp" "$name.original.cpp"
    "$CPPL_FORMAT" -i "$name.cpp" || fail "cppl-format refused $name"
    if [ -n "$canonical" ]; then
        diff -u "$canonical" "$name.cpp" > "$name.layout.diff" \
            || fail "formatting $name did not give the canonical layout" "$name.layout.diff"
    fi
    if [ "$(grep -c '//' "$name.original.cpp")" -ne "$(grep -c '//' "$name.cpp")" ]; then
        fail "formatting $name lost a comment"
    fi
    "$CPPL_FORMAT" --check "$name.cpp" || fail "$name is not canonical after -i"
    cp "$name.cpp" "$name.once.cpp"
    "$CPPL_FORMAT" -i "$name.cpp" || fail "cppl-format refused formatted $name"
    cmp -s "$name.cpp" "$name.once.cpp" || fail "a second cppl-format pass changed $name"
    for std in c++17 c++20 c++23; do
        evidence "$name" "$std" after
        diff -u "$name.before.$std.norm" "$name.after.$std.norm" > "$name.$std.diff" \
            || fail "formatting $name changed its evidence in $std" "$name.$std.diff"
        cmp -s "$name.before.$std.summary" "$name.after.$std.summary" \
            || fail "formatting $name changed what rechecks in $std" "$name.after.$std.report"
    done
}

# The committed fixtures are canonical. Each `let` header is written without
# its separators (but for the one after a closing `>`, which would make `>=`)
# and its line without indentation; formatting restores the fixture exactly.
for fixture in proof_bindings proof_let value_bindings value_bindings_written; do
    "$CPPL_FORMAT" --check "$FIXTURES/$fixture.cpp" || fail "fixtures/$fixture.cpp is not canonical"
    grep -Eq '^ +let [A-Za-z_0-9]+ = ' "$FIXTURES/$fixture.cpp" \
        || grep -Eq '^ +let [A-Za-z_0-9]+ : ' "$FIXTURES/$fixture.cpp" \
        || fail "fixtures/$fixture.cpp holds no binding to lay out"
    sed -E -e 's/^ +let ([A-Za-z_0-9]+) : /let \1:/' -e 's/^ +let ([A-Za-z_0-9]+) = /let \1=/' \
        -e '/^let /s/([^>]) = /\1=/' "$FIXTURES/$fixture.cpp" > "$fixture.cpp"
    roundtrip "$fixture" "$FIXTURES/$fixture.cpp"
done

# Bindings in bodies of mathematical Laws, every form, beside comments, in an
# arm of a binding's body and after one.
cat > laws.cpp <<'EOF'
law named(@Type T,@Fn<T,T,T> op,T a,T b) expects(idem : forall(T x){op(x,x)==x})
    proves(op(op(a,b),op(a,b))==op(a,b))
{
// the term once
      let s:T=op(a,b);
  exact idem(s);
}
law nested(@Type T,@Fn<T,T,T> op,T a,T b) expects(idem : forall(T x){op(x,x)==x})
    proves(op(op(op(a,b),op(a,b)),op(op(a,b),op(a,b)))==op(a,b))
{
    let s:T=op(a,b);
  let t : T=op(s,s);
    let inner:t==s=idem(s); // stated
let outer=idem(t);
}
law applied(@Type T,@Fn<T,T> f,T a) expects(fix : forall(T x){f(f(x))==x}) proves(f(f(f(f(a))))==a)
{
    let twice:@Fn<T,T> =lambda(T x){f(f(x))};
    let once:twice(twice(a))==twice(a)=fix(twice(a));
    let last=fix(a);
}
law formers(@Seq<@Z> xs,@N i,bool c) expects(k : i<size(xs)) proves(at(xs,i,k)==at(xs,i,k) && (c==c))
{
    let n:@N=i;
    let ys :@Seq<@Z> = xs;
    let d:bool=c;
    let same:at(ys,n,k)==at(xs,i,k)={ }
    let flag : d==c={ }
}
EOF
roundtrip laws
grep -Fq '    let s : T = op(a, b);' laws.cpp || fail "a value binding did not get its header" laws.cpp
grep -Fq '    let inner : t==s = idem(s); // stated' laws.cpp || fail "a stated binding lost its line" laws.cpp
grep -Fq '    let outer = idem(t);' laws.cpp || fail "an inferred binding did not get its header" laws.cpp
grep -Fq '    let flag : d==c = {' laws.cpp || fail "a binding proved by a body did not get its header" laws.cpp

# The other statements of a mathematical Law's body: `cases` over an
# inductive value with an omitted case and over a disjunction, `decompose`,
# `rewrite` and `contradiction`, out of layout, with bindings in their arms.
cat > statements.cpp <<'EOF'
@inductive Count { Zero; Succ(Count); }
law apart(Count x) expects(h0 : x != Zero) proves(x == Succ(match(x){Zero=>x,Succ(q)=>q}))
{
cases x {
omit Count::Zero by contradiction h0;
   Count::Succ(p) => { assume h : x == Succ(p);
exact h; }
}
}
law split(@Prop A,@Prop B,@Prop G) expects(d : A || B,l : A ==> G,r : B ==> G) proves(G)
{
  cases d {
      alternative<1> => {
 assume b : B;
 let g : B ==> G=r;
  exact g;
      }
   alternative<0> => { assume a : A;
     exact l; }
  }
}
law witness(@Type T,@Fn<T,@Prop> P,@Fn<T,@Prop> Q,@Prop G)
    expects(h : exists(T x){P(x) && Q(x)},k : forall(T y){Q(y) ==> G}) proves(G)
{
decompose h { components(w,p,q) => {   let found=k(w);
exact found; } }
}
law shifted(@Type T,@Fn<T,@Prop> P,@Fn<T,T> f,T a,T b) expects(e : a==b,h : P(f(b))) proves(P(f(a)))
{
rewrite e;
      exact h;
}
law below(@N x,@Fn<@N,@Prop> P) expects(h : x < @N(0)) proves(P(x))
{   contradiction h; }
EOF
roundtrip statements
for line in '        omit Count::Zero by contradiction h0;' '        Count::Succ(p) => {' '            exact h;' \
    '        alternative<1> => {' '            let g : B ==> G = r;' '    decompose h {' \
    '        components(w, p, q) => {' '            let found = k(w);' '    rewrite e;' '    contradiction h;'; do
    grep -Fxq -- "$line" statements.cpp || fail "a statement of a Law's body is not laid out: '$line'" statements.cpp
done
