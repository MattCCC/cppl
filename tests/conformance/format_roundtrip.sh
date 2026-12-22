#!/usr/bin/env bash
# Parse, format, parse: the productions of docs/GRAMMAR.md written in a
# non-canonical layout survive cppl-format unchanged in meaning. Each program
# compiles to evidence in every target standard, is rewritten with
# `cppl-format -i`, and compiles again to the same obligations with the same
# goals and the same proofs; only source positions and the position-derived
# obligation identities may move. Formatting is idempotent: a second pass
# changes no byte and `--check` accepts the result.
# SPEC: FORALL-003, SCHEMA-016, SCHEMA-018, CONTRACT-004, REFINE-016, MEM-031
set -euo pipefail

CPPL="$1"
WORK="$3"
RECHECK="$5"
CPPL_FORMAT="$6"
mkdir -p "$WORK"
run=$(mktemp -d "$WORK/roundtrip.XXXXXX")
cd "$run"

fail() {
    echo "$1" >&2
    if [ -n "${2:-}" ]; then cat "$2" >&2; fi
    exit 1
}

# The identity of an obligation, its `(at FILE LINE COLUMN)` and the line a
# loop's obligations name it by follow the layout; everything else in the
# evidence is the meaning of the program.
normalize() {
    sed -e 's/(obligation [0-9]*:[0-9a-f]* /(obligation /' \
        -e 's/(at [0-9]*:[^ ]* [0-9]* [0-9]*)/(at)/g' \
        -e 's/[0-9]*:\([^ ()]* loop\) at line [0-9]* /\1 at line /g' "$1"
}

# evidence NAME STD TAG: compile NAME.cpp in STD to NAME.TAG.STD.ev, recheck it
# with every obligation proven, and keep its normalized form.
evidence() {
    local name=$1 std=$2 tag=$3
    "$CPPL" -std="$std" "$name.cpp" -o "$name.$tag.$std" --cppl-emit-evidence="$name.$tag.$std.ev" \
        > "$name.$tag.$std.log" 2>&1 || fail "$name ($tag) was refused in $std" "$name.$tag.$std.log"
    "$RECHECK" "$name.$tag.$std.ev" > "$name.$tag.$std.report" 2>&1 \
        || fail "$name ($tag) did not recheck in $std" "$name.$tag.$std.report"
    grep -Eq ' 0 trusted, 0 rejected of [1-9][0-9]* obligations' "$name.$tag.$std.report" \
        || fail "$name ($tag): not every obligation proven in $std" "$name.$tag.$std.report"
    normalize "$name.$tag.$std.ev" > "$name.$tag.$std.norm"
}

# roundtrip NAME: NAME.cpp is not canonical; formatting it keeps its evidence
# in every standard and a second pass is a no-op.
roundtrip() {
    local name=$1 std
    if "$CPPL_FORMAT" --check "$name.cpp" > /dev/null 2>&1; then
        fail "$name is already canonical, so formatting it tests nothing"
    fi
    for std in c++17 c++20 c++23; do
        evidence "$name" "$std" before
    done
    cp "$name.cpp" "$name.original.cpp"
    "$CPPL_FORMAT" -i "$name.cpp" || fail "cppl-format refused $name"
    cmp -s "$name.cpp" "$name.original.cpp" && fail "cppl-format left $name unchanged"
    "$CPPL_FORMAT" --check "$name.cpp" || fail "$name is not canonical after -i"
    cp "$name.cpp" "$name.once.cpp"
    "$CPPL_FORMAT" -i "$name.cpp" || fail "cppl-format refused formatted $name"
    cmp -s "$name.cpp" "$name.once.cpp" || fail "a second cppl-format pass changed $name"
    for std in c++17 c++20 c++23; do
        evidence "$name" "$std" after
        diff -u "$name.before.$std.norm" "$name.after.$std.norm" > "$name.$std.diff" \
            || fail "formatting $name changed its evidence in $std" "$name.$std.diff"
    done
}

# Connectives: `==>` right-associative under `<==>`, `&&` and `||` binding
# tighter, `->` as member access inside an implication.
cat > connectives.cpp <<'EOF'
law   imply( @Prop P ,@Prop Q,  @Prop R )
  expects(P==>Q==>R)   expects (P&&Q)
      proves (R);
law same(@Prop P,@Prop Q)proves((P<==>Q)==>(Q<==>P));
law either( @Prop P, @Prop Q )  expects( P||Q ) expects (P==>Q)  expects(Q==>Q) proves( Q );
struct Cell {
    int ready;
    verified int peek() const
    expects(this->ready>=0==>this->ready<100)    ensures(this->ready>0==>result==this->ready)
    { if (ready > 0) { return ready; } return 0; }
};
int main(){ Cell c{3}; return c.peek()==3 ? 0 : 1; }
EOF
roundtrip connectives

# Contracts, refinement types and quantifiers.
cat > contracts.cpp <<'EOF'
type   Small = int where (self>=0 && self<100);
verified int next(Small x)   expects(x<99)
  ensures(result==x+1)   ensures (result>0)
{ return x + 1; }
law bounded( unsigned x )expects(x<10u)proves(x+1u<=10u);
law every( unsigned x )proves( (forall(unsigned y){y==y}) ==> x==x );
int main(){ return next(4) == 5 ? 0 : 1; }
EOF
roundtrip contracts

# Postfix index and member notation, and the three `let` forms of a Law's
# body: a value binding, an inferred proof binding and a written one.
cat > bodies.cpp <<'EOF'
law read( @Type T,@Seq<@Seq<T>> m,@N i,@N j,T x )expects( h:i<m.size(),g:j<m[i].size(),m[i][j]==x )proves(x==m[i, j]);
law named(@Type T,@Fn<T,T,T> op,T a,T b)   expects(idem:forall(T x){op(x,x)==x})
proves(op(op(a,b),op(a,b))==op(a,b))
{
      let s:T=op(a,b);
  let h=idem(s);
    let k : op(s,s)==s = idem(s);
  exact h;
}
int main(){return 0;}
EOF
roundtrip bodies

# The `let` forms of a proof body.
cat > lets.cpp <<'EOF'
pure unsigned identity(unsigned x) { return x; }
law identity_at_zero(unsigned x) expects(x==0u) proves(identity(x)==0u);
proof identity_at_zero_holds(unsigned x) proves(identity_at_zero(x)) { assume h:x==0u; rewrite h; refl; }
law successor_at_zero(unsigned x) expects(x==0u) proves(identity(x)+1u==1u);
proof successor_at_zero_holds(unsigned x) proves(successor_at_zero(x))
{ assume h:x==0u; let s:@Z=@Z(x)+1;   let z=identity_at_zero_holds(x);
  let w:identity(x)==0u={ exact z; } rewrite w; refl; }
int main(){ return identity(0u) == 0u ? 0 : 1; }
EOF
roundtrip lets

# Every kind of mathematical declaration and type keyword, match arms and
# the operator levels of a mathematical unit.
cat > declarations.cpp <<'EOF'
@inductive Color{Red;Blue;}
@inductive Count {Zero; Succ(Count);}
@structure Ops(@Type T){T e;@Fn<T,T,T> op;}
@def twice(@N n):@N=n+n;
@def flip(Color c) : Color = match(c){Red=>Blue,Blue=>Red};
@quotient Same(@Z x,@Z y)=x==y;
@lift successor(Same x):@Z=x+@Z(1);
law arms(Color c)proves(flip(flip(c))==c);
law counted(Count c)proves(Succ(c)==Succ(c));
law lift(Same x)proves(successor(x)==successor(x));
law units()proves(twice(@N(2))==@N(4));
law order(@N a,@N b)expects(a<=b,b<a+@N(1))proves(a==b&&!(a!=b)&&@Z(a)-@Z(b)*@Z(1)==-@Z(0));
law choice(@N a,@N b)proves((a<b?a:b)<=b);
law lifted(@Level u,@Type<u+1> T,T x)proves(x==x);
law neutral(@Type T,@Instance<Ops<T>> m,T x)expects(left:forall(T y){m.op(m.e,y)==y})proves(m.op(m.e,x)==x);
law indexed(@Family(@Type U,@N i){@Type} G,@N k,G(@N,k) y,@Sized<@Z,k+@N(1)> z,@Fin<k+@N(1)> j)proves(value(j)<k+@N(1));
law dependent(@Sigma(@N n){@Sized<@Z,n>} p,@Subtype(@N k){k<@N(3)} q)proves(value(q)<@N(3)&&size(snd(p))==fst(p));
int main(){return 0;}
EOF
roundtrip declarations

# Proof statements with an omitted case, an `unsafe` function, a range-based
# for with its invariant and a ghost local.
cat > statements.cpp <<'EOF'
#include <array>
enum class Mode : int { on = 1, off = 2 };
law fixed(Mode m)expects(m==Mode::on)proves(Eq<bool>(m==Mode::on,true));
proof fixed_holds(Mode m) proves(fixed(m))
{ assume is_on:m==Mode::on;
  cases m { Mode::on=>{ rewrite is_on; refl; }
  omit Mode::off by contradiction is_on;   omit unnamed by contradiction is_on; } }
unsafe int raw(const int* p) { return *p; }
verified unsigned largest(const std::array<unsigned, 3>& xs) ensures(result<10u)
{ unsigned best = 0u;
  for (unsigned x : xs) invariant(best<10u) { if (x > best && x < 10u) { best = x; } }
  return best; }
verified int kept(int x) ensures(result==x) { ghost int seen = x; return x; }
int main(){ std::array<unsigned, 3> xs{1u, 7u, 3u}; int v = 4; return largest(xs) == 7u && kept(2) == 2 && raw(&v) == 4 ? 0 : 1; }
EOF
roundtrip statements

# Resource contracts: sized and unsized capabilities conjoined and in
# parentheses, and the guarded capability in each spelling of its null test.
cat > resources.cpp <<'EOF'
verified void put(unsigned* p) expects(writable(p)) { *p = 7u; }
verified unsigned copy_first(const unsigned* from,unsigned* to,unsigned n)
  expects(n>1u&&readable(from,n)&&(writable(to,n)))   ensures(result==result)
{ const unsigned first = from[0u]; to[1u] = first; put(to); return first; }
verified void clear_flag(bool* out) expects(out==nullptr||writable(out)) { if (out != nullptr) { *out = false; } }
verified int odd_into(int value,bool* odd)expects(nullptr!=odd==>writable(odd))ensures(result==value)
{ if (odd == nullptr) { return value; } *odd = value % 2 != 0; return value; }
verified int peek(const int* p) expects(nullptr==p||readable(p)) ensures(result==result)
{ if (p == nullptr) { return 0; } return *p; }
int main(){ unsigned in[2] = {3u, 4u}; unsigned out[2] = {0u, 0u}; bool odd = false; int v = 5;
  return copy_first(in, out, 2u) == 3u && odd_into(3, &odd) == 3 && peek(&v) == 5 ? 0 : 1; }
EOF
roundtrip resources
