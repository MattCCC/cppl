#!/usr/bin/env bash
# SPEC: SCHEMA-063 SCHEMA-089 SCHEMA-090 SCHEMA-091 SCHEMA-092 SCHEMA-080 SCHEMA-081 PROOF-008 PROOF-016
# SPEC: CASE-004 SCHEMA-074
# RFC 0066: `induction` over a chain inductive type and over @N, a fact
# applied at a written term of any form, and `rewrite` with an earlier Law
# or an inferred binding, in the body of a mathematical Law. The reader
# checks the `induction` and `instance` edges; nothing else is assumed.
set -euo pipefail
cppl=$1
recheck=$5
support=$(cd "$(dirname "$0")/../support" && pwd)
mkdir -p "$3"
cd "$(mktemp -d "$3/induction.XXXXXXXX")"

proven() {
    local name=$1 count=$2
    cat > "$name.cpp"
    for std in c++17 c++20 c++23; do
        "$cppl" -std=$std -fsyntax-only "$name.cpp" --cppl-emit-evidence="$name.$std.ev"
        "$recheck" "$name.$std.ev" > "$name.report.$std"
        grep -Fq "$count proven assumption-free, 0 proven relative to trusted premises, 0 trusted, 0 rejected of $count obligations," \
            "$name.report.$std"
    done
    cmp "$name.c++17.ev" "$name.c++20.ev"
    cmp "$name.c++20.ev" "$name.c++23.ev"
}

# SCHEMA-089, SCHEMA-090. A property of every value of a chain type: the
# hypothesis named and used, used at two occurrences, a fact about the
# subject supposed again in each arm, the short form, a leading binder of
# the goal, and an induction inside a `cases` arm.
proven chain 41 <<'CPP'
@inductive Count { Zero; Succ(Count); }
law constant(@Fn<Count,@N> f,Count c) expects(step : forall(Count x){ f(Succ(x)) == f(x) }) proves(f(c) == f(Zero))
{
    induction c {
        Zero => { }
        Succ(k) => {
            assume ih : f(k) == f(Zero);
            rewrite step(k);
            exact ih;
        }
    }
}
law principle(@Fn<Count,@Prop> P,Count c) expects(z : P(Zero),s : forall(Count x){ P(x) ==> P(Succ(x)) }) proves(P(c))
{
    induction c {
        Succ(k) => {
            assume ih : P(k);
            exact s(k);
        }
        Zero => { exact z; }
    }
}
law doubled(@Fn<Count,@N> f,Count c) expects(z : f(Zero) == @N(0),s : forall(Count x){ f(Succ(x)) == f(x) + f(x) })
    proves(f(c) == @N(0))
{
    induction c {
        Zero => { exact z; }
        Succ(k) => {
            assume ih : f(k) == @N(0);
            rewrite s(k);
            rewrite ih;
        }
    }
}
law carried(@Fn<Count,@Prop> P,Count c) expects(s : forall(Count x){ P(Succ(x)) ==> P(x) },h : P(c)) proves(P(Zero))
{
    induction c {
        Zero => { exact h; }
        Succ(k) => {
            assume ih : P(k) ==> P(Zero);
            exact ih;
        }
    }
}
law automatic(@Fn<Count,@N> f,Count c) expects(step : forall(Count x){ f(Succ(x)) == f(x) }) proves(f(c) == f(Zero))
{
    induction c;
}
law leading(@Fn<Count,@N> f) expects(step : forall(Count x){ f(Succ(x)) == f(x) }) proves(forall(Count c){ f(c) == f(Zero) })
{
    induction c;
}
CPP
proven nested 13 <<'CPP'
@inductive Count { Zero; Succ(Count); }
law nested(@Fn<Count,@Prop> P,@Fn<Count,@Prop> Q,Count c,Count e)
    expects(z : P(Zero),s : forall(Count x){ P(x) ==> P(Succ(x)) },d : Q(e) || !Q(e)) proves(P(c))
{
    cases d {
        alternative<1> => {
            induction c {
                Succ(k) => {
                    assume ih : P(k);
                    exact s(k);
                }
                Zero => { exact z; }
            }
        }
        alternative<0> => { induction c; }
    }
}
CPP
# SCHEMA-090. An induction proves the goal of the place where it stands: in
# the base arm of another induction, in the body of a binding, and in a
# successor arm, over another variable, with the hypothesis about it as a
# fact of its motive.
proven deeper 45 <<'CPP'
@inductive Count { Zero; Succ(Count); }
law level(@Fn<Count,@N> f,Count a,Count b) expects(z : f(Zero) == @N(0),s : forall(Count x){ f(Succ(x)) == f(x) })
    proves(f(a) == f(b))
{
    induction a {
        Zero => { induction b; }
        Succ(k) => {
            assume ih : f(k) == f(b);
            rewrite s(k);
            exact ih;
        }
    }
}
law flat(@Fn<Count,@N> f,Count a,Count b) expects(z : f(Zero) == @N(0),s : forall(Count x){ f(Succ(x)) == f(x) })
    proves(f(a) == f(b))
{
    let za : f(a) == @N(0) = {
        induction a {
            Zero => { exact z; }
            Succ(k) => {
                assume ih : f(k) == @N(0);
                rewrite s(k);
                exact ih;
            }
        }
    }
    let zb : f(b) == @N(0) = { induction b; }
    rewrite za;
    rewrite zb;
}
law related(@Fn<Count,Count,@Prop> R,Count a,Count b)
    expects(base : forall(Count y){ R(Zero, y) },step : forall(Count x,Count y){ R(x, y) ==> R(Succ(x), y) })
    proves(R(a, b))
{
    induction a {
        Zero => { exact base(b); }
        Succ(k) => {
            assume ih : R(k, b);
            induction b {
                Zero => { exact step(k, Zero); }
                Succ(m) => { exact step(k, Succ(m)); }
            }
        }
    }
}
CPP

# SCHEMA-063, SCHEMA-090. The same over @N: `zero` and `successor(m)`.
proven natural 11 <<'CPP'
law level(@Fn<@N,@Prop> P,@N n) expects(z : P(@N(0)),s : forall(@N m){ P(m) ==> P(m + @N(1)) }) proves(P(n))
{
    induction n {
        zero => { exact z; }
        successor(m) => {
            assume ih : P(m);
            exact s(m);
        }
    }
}
law levelled(@Fn<@N,@Prop> P,@N n) expects(z : P(@N(0)),s : forall(@N m){ P(m) ==> P(m + @N(1)) }) proves(P(n))
{
    induction n;
}
CPP

# SCHEMA-091. A fact at a term the automation does not collect: a match,
# a constructor, a choice, an element read with its witness; with an
# owed antecedent and through a binding.
proven instances 17 <<'CPP'
@inductive Count { Zero; Succ(Count); }
law field(@Fn<Count,@Prop> p,Count c) expects(every : forall(Count x){ p(x) })
    proves(p(match(c){ Zero => c, Succ(q) => q }))
{
    exact every(match(c){ Zero => c, Succ(q) => q });
}
law built(@Fn<Count,@Prop> p,Count c) expects(every : forall(Count x){ p(x) }) proves(p(Succ(c)))
{
    exact every(Succ(c));
}
law owed(@Fn<Count,@Prop> d,@Fn<Count,@Prop> p,Count c) expects(every : forall(Count x){ d(x) ==> p(x) },dc : d(Succ(c)))
    proves(p(Succ(c)))
{
    exact every(Succ(c));
}
law bound(@Fn<Count,@Prop> p,Count c) expects(every : forall(Count x){ p(x) }) proves(p(Succ(c)))
{
    let h = every(Succ(c));
    exact h;
}
law arm(@Fn<Count,@Prop> p,Count c) expects(every : forall(Count x){ p(x) },h0 : c != Zero)
    proves(p(match(c){ Zero => c, Succ(q) => q }))
{
    cases c {
        omit Count::Zero by contradiction h0;
        Count::Succ(r) => { exact every(r); }
    }
}
CPP

# SCHEMA-091. A choice and an element read with its witness, in a unit of
# their own.
proven readings 2 <<'CPP'
law chosen(@Fn<@Z,@Prop> p,@Z a,@Z b) expects(every : forall(@Z x){ p(x) }) proves(p(a < b ? a : b))
{
    exact every(a < b ? a : b);
}
law element(@Fn<@Z,@Prop> p,@Seq<@Z> s,@N i) expects(every : forall(@Z x){ p(x) },h : i < size(s)) proves(p(at(s,i,h)))
{
    exact every(at(s,i,h));
}
CPP

# SCHEMA-074, SCHEMA-091. A fact at a term where it computes: a match on its
# variable takes the arm of the constructor. An equation of numbers, which
# the scalar reading of the goal alone does not prove, is the instance too.
proven computed 2 <<'CPP'
@inductive Count { Zero; Succ(Count); }
law predecessor(@Fn<Count,@Prop> p,Count c)
    expects(every : forall(Count x){ p(match(x){ Zero => Zero, Succ(k) => k }) }) proves(p(c))
{
    exact every(Succ(c));
}
law summed(@Fn<@N,@N> f,@Fn<@N,@N> g,@N a,@N b) expects(h : forall(@N x){ f(x) == g(x) })
    proves(f(a + b) == g(a + b))
{
    exact h(a + b);
}
CPP

# SCHEMA-007. Only a binder of an inductive type or of `bool` that the Law
# reads is a case subject: an inductive type of the unit that a Law does not
# mention changes nothing about how that Law is proven.
proven unrelated 5 <<'CPP'
@inductive Count { Zero; Succ(Count); }
law same(Count c) proves(c == c);
law chosen(@Fn<@Z,@Prop> p,@Z a,@Z b) expects(every : forall(@Z x){ p(x) }) proves(p(a < b ? a : b))
{
    exact every(a < b ? a : b);
}
law element(@Fn<@Z,@Prop> p,@Seq<@Z> s,@N i) expects(every : forall(@Z x){ p(x) },h : i < size(s)) proves(p(at(s,i,h)))
{
    exact every(at(s,i,h));
}
law plain(@Fn<@Z,@Prop> p,@Z a) expects(h : p(a)) proves(p(a) || p(a + @Z(1)));
law flag(bool b,@Fn<bool,@Prop> p) expects(t : p(true),f : p(false)) proves(p(b));
CPP

# SCHEMA-007, SCHEMA-036, SCHEMA-090. A Law whose statement needs the cases
# of a binder gets them whatever else it contains: a match on the binder in
# arithmetic, a fact quantified over the successor, a proposition parameter,
# a second binder of the type. The match is never an opaque value first.
proven automatic 26 <<'CPP'
@inductive Count { Zero; Succ(Count); }
law constant(Count c) proves (match (c){ Zero => @N(5), Succ(p) => @N(5) } == @N(5));
law sum(Count c,@N n) proves (match (c){ Zero => n + @N(1), Succ(p) => @N(1) + n } == n + @N(1));
law plain(@Fn<Count,@Prop> P,Count c) expects(z : P(Zero),s : forall(Count x){ P(Succ(x)) }) proves(P(c));
law split(@Prop A,@Fn<Count,@Prop> P,Count c) expects(z : P(Zero),s : forall(Count x){ P(Succ(x)) }) proves(P(c));
law second(@Fn<Count,@Prop> P,Count a,Count c) expects(z : P(Zero),s : forall(Count x){ P(Succ(x)) }) proves(P(c));
law scalar(Count c,@N n) proves (match (c){ Zero => n, Succ(p) => n } + @N(0) == match (c){ Zero => n, Succ(p) => n });
CPP
proven enumerated 5 <<'CPP'
@inductive Light { Stop; Go; }
law lit(Light l) proves (match (l){ Stop => @N(5), Go => @N(5) } == @N(5));
law add(Light l,@N n) proves (match (l){ Stop => n + @N(1), Go => @N(1) + n } == n + @N(1));
CPP

# SCHEMA-092. `rewrite` with an earlier Law at its arguments, and with a
# binding whose proposition was inferred from a fact or from a Law.
proven rewrites 13 <<'CPP'
law comm(@Type T,@Fn<T,T,T> op,T a,T b) expects(c : forall(T x,T y){op(x,y) == op(y,x)}) proves(op(a,b) == op(b,a));
law byLaw(@Type T,@Fn<T,T,T> op,@Fn<T,@Prop> P,T a,T b)
    expects(c : forall(T x,T y){op(x,y) == op(y,x)},h : P(op(b,a))) proves(P(op(a,b)))
{
    rewrite comm(op,a,b);
    exact h;
}
law byBinding(@Type T,@Fn<T,T> f,@Fn<T,@Prop> P,T a,T b) expects(e : forall(T x){f(x) == x},h : P(a)) proves(P(f(a)))
{
    let k = e(a);
    rewrite k;
    exact h;
}
law byLawBinding(@Type T,@Fn<T,T,T> op,@Fn<T,@Prop> P,T a,T b)
    expects(c : forall(T x,T y){op(x,y) == op(y,x)},h : P(op(b,a))) proves(P(op(a,b)))
{
    let k = comm(op,a,b);
    rewrite k;
    exact h;
}
CPP

refuse() {
    local name=$1 message=$2
    cat > "$name.cpp"
    if "$cppl" -std=c++20 -fsyntax-only "$name.cpp" --cppl-emit-evidence="$name.ev" 2> "$name.err"; then
        echo "$name was accepted" >&2
        exit 1
    fi
    grep -Fq "$message" "$name.err"
    test ! -e "$name.ev"
}

# CASE-004. Each label has exactly one arm, with the binders its case has.
refuse missing "the case 'Succ' has no arm" <<'CPP'
@inductive Count { Zero; Succ(Count); }
law missing(@Fn<Count,@N> f,Count c) expects(step : forall(Count x){ f(Succ(x)) == f(x) }) proves(f(c) == f(Zero))
{
    induction c {
        Zero => { }
    }
}
CPP
refuse twice "the case 'Zero' is covered twice" <<'CPP'
@inductive Count { Zero; Succ(Count); }
law twice(@Fn<Count,@N> f,Count c) expects(step : forall(Count x){ f(Succ(x)) == f(x) }) proves(f(c) == f(Zero))
{
    induction c {
        Zero => { }
        Zero => { }
        Succ(k) => { }
    }
}
CPP
refuse label "'zero' is not a case of an induction over 'Count'" <<'CPP'
@inductive Count { Zero; Succ(Count); }
law label(@Fn<Count,@N> f,Count c) expects(step : forall(Count x){ f(Succ(x)) == f(x) }) proves(f(c) == f(Zero))
{
    induction c {
        zero => { }
        Succ(k) => { }
    }
}
CPP
refuse unnamed "the case 'Succ' binds one name" <<'CPP'
@inductive Count { Zero; Succ(Count); }
law unnamed(@Fn<Count,@N> f,Count c) expects(step : forall(Count x){ f(Succ(x)) == f(x) }) proves(f(c) == f(Zero))
{
    induction c {
        Zero => { }
        Succ => { }
    }
}
CPP
refuse taken "the name 'f' is already bound in this proof" <<'CPP'
@inductive Count { Zero; Succ(Count); }
law taken(@Fn<Count,@N> f,Count c) expects(step : forall(Count x){ f(Succ(x)) == f(x) }) proves(f(c) == f(Zero))
{
    induction c {
        Zero => { }
        Succ(f) => { }
    }
}
CPP
# SCHEMA-090. The hypothesis is a fact of the successor arm only, at its
# predecessor only.
refuse outside "assume names neither an unnamed premise nor the antecedent of the goal" <<'CPP'
@inductive Count { Zero; Succ(Count); }
law outside(@Fn<Count,@N> f,Count c) expects(step : forall(Count x){ f(Succ(x)) == f(x) }) proves(f(c) == f(Zero))
{
    induction c {
        Zero => { assume ih : f(c) == f(Zero); }
        Succ(k) => { }
    }
}
CPP
refuse elsewhere "assume names neither an unnamed premise nor the antecedent of the goal" <<'CPP'
@inductive Count { Zero; Succ(Count); }
law elsewhere(@Fn<Count,@N> f,Count c) expects(step : forall(Count x){ f(Succ(x)) == f(x) }) proves(f(c) == f(Zero))
{
    induction c {
        Zero => { }
        Succ(k) => { assume ih : f(Succ(k)) == f(Zero); }
    }
}
CPP
# SCHEMA-007. The cases decide a match on the binder: a false claim about
# it stays refused, in every case and as an opaque value.
refuse wrong "law 'wrong' is not proven" <<'CPP'
@inductive Count { Zero; Succ(Count); }
law wrong(Count c) proves (match (c){ Zero => @N(0), Succ(p) => @N(1) } == @N(7));
CPP
refuse liar "law 'liar' is not proven" <<'CPP'
@inductive Count { Zero; Succ(Count); }
law liar(Count c) proves (match (c){ Zero => @N(0), Succ(p) => @N(0) } == match (c){ Zero => @N(1), Succ(p) => @N(1) });
CPP
refuse other "law 'other' is not proven" <<'CPP'
@inductive Light { Stop; Go; }
law other(Light l,@N n) proves (match (l){ Stop => n, Go => n + @N(1) } == n);
CPP
refuse unrelatedUnproven "mathematical declaration 'bad': typed Law is not proven" <<'CPP'
@inductive Count { Zero; Succ(Count); }
law same(Count c) proves(c == c);
law bad(@Fn<@Z,@Prop> p,@Z a) proves(p(a));
CPP
refuse unsupported "typed Law is not proven" <<'CPP'
@inductive Count { Zero; Succ(Count); }
law unsupported(@Fn<Count,@N> f,Count c) proves(f(c) == f(Zero))
{
    induction c;
}
CPP
refuse enumeration "'induction' takes a variable of a chain inductive type or of @N, and 'l' is neither" <<'CPP'
@inductive Light { Stop; Go; }
law enumeration(@Fn<Light,@Prop> P,Light l) expects(s : P(Stop),g : P(Go)) proves(P(l))
{
    induction l;
}
CPP
refuse integer "'induction' takes a variable of a chain inductive type or of @N, and 'z' is neither" <<'CPP'
law integer(@Fn<@Z,@Prop> P,@Z z) expects(h : forall(@Z y){ P(y) }) proves(P(z))
{
    induction z;
}
CPP
refuse dependent "'induction n' generalises no binder, and the type of 's' reads it" <<'CPP'
law dependent(@Fn<@N,@Prop> P,@N n,@Sized<@Z,n> s) expects(z : P(@N(0)),t : forall(@N m){ P(m) ==> P(m + @N(1)) })
    proves(P(n))
{
    induction n;
}
CPP
refuse absent "'induction' takes a variable in scope, and 'q' is none" <<'CPP'
@inductive Count { Zero; Succ(Count); }
law absent(@Fn<Count,@N> f,Count c) expects(step : forall(Count x){ f(Succ(x)) == f(x) }) proves(f(c) == f(Zero))
{
    induction q;
}
CPP
refuse inferred "the fact 'h' states an inferred proposition about 'c'" <<'CPP'
@inductive Count { Zero; Succ(Count); }
law general(@Type T,T a) proves(forall(T y){ a == a });
law inferred(@Fn<Count,@N> f,Count c) expects(step : forall(Count x){ f(Succ(x)) == f(x) }) proves(f(c) == f(Zero))
{
    let h = general(c);
    induction c;
}
CPP
# SCHEMA-091. An instance term of another type than the binder.
refuse mistyped "an argument is not of the domain that the fact quantifies" <<'CPP'
@inductive Count { Zero; Succ(Count); }
law mistyped(@Fn<Count,@Prop> p,@N n,Count c) expects(every : forall(Count x){ p(x) }) proves(p(c))
{
    exact every(n);
}
CPP
# SCHEMA-074. The instance is what the match computes to, and nothing else.
refuse mismatched "the evidence states another proposition than the goal" <<'CPP'
@inductive Count { Zero; Succ(Count); }
law mismatched(@Fn<Count,@Prop> p,Count c)
    expects(every : forall(Count x){ p(match(x){ Zero => Zero, Succ(k) => k }) }) proves(p(Succ(c)))
{
    exact every(Succ(c));
}
CPP
# SCHEMA-092. A Law whose conclusion reads a type parameter has no
# written form to rewrite with.
refuse typed "reads the conclusion of 'swap' at its arguments, and that reads a type parameter" <<'CPP'
law swap(@Type T,T a,T b) proves(forall(T y){ a == a } ==> a == a);
law typed(@Type T,@Fn<T,@Prop> P,T a,T b) expects(h : P(a)) proves(P(a))
{
    rewrite swap(a,b);
    exact h;
}
CPP

# SCHEMA-089. The reader checks each edge itself: a damaged edge is
# refused by its own check. Every edit keeps the length of the
# certificate, so the framing still reads.
tamper() {
    local source=$1 name=$2 reason=$3
    awk -v from="$4" -v to="$5" -f "$support/replace-first.awk" "$source" > "$name.ev"
    if cmp -s "$source" "$name.ev" || test "$(wc -c < "$source")" != "$(wc -c < "$name.ev")" ||
        "$recheck" "$name.ev" > "$name.log" 2>&1 || ! grep -Fxq "cppl-recheck: rejected: $reason" "$name.log"; then
        cat "$name.log" >&2
        exit 1
    fi
}
tamper chain.c++20.ev slot 'malformed induction edge' '(induction 0)' '(induction 1)'
tamper instances.c++20.ev elsewhere 'premise instance names no premise in force' '(instance 0 ' '(instance 9 '
