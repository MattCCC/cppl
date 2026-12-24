#!/usr/bin/env bash
# SPEC: SCHEMA-040 SCHEMA-077 SCHEMA-085 SCHEMA-086 SCHEMA-087 SCHEMA-088 SCHEMA-091 SCHEMA-096
# Typed quotients (RFC 0064): a quotient over a pair or function carrier is
# read as its relation, its equivalence and each lift's independence are
# proven Laws before any use, each by the automation or by an earlier Law with
# the same statement, and a value of it is observed only by its lifts and by
# equality. Each accepted unit is checked from source to independent replay and
# leaves no trace in the projection; each refusal names its rule.
set -euo pipefail
cppl=$1
recheck=$5
mkdir -p "$3"
cd "$(mktemp -d "$3/quotients.XXXXXXXX")"

accept() {
    local name=$1 count=$2
    cat > "$name.cpp"
    "$cppl" -std=c++20 -fsyntax-only "$name.cpp" --cppl-emit-evidence="$name.ev" \
        --cppl-emit-projection="$name.ii"
    "$recheck" "$name.ev" > "$name.log"
    grep -Fq "$count proven assumption-free, 0 proven relative to trusted premises, 0 trusted, 0 rejected of $count obligations," "$name.log"
    if grep -Eq '@quotient|@lift|@Sigma|@Fn|pair\(' "$name.ii"; then exit 1; fi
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

diff='@quotient Diff(@Sigma(@Z n){@Z} p, @Sigma(@Z n){@Z} q) = fst(p) + snd(q) == fst(q) + snd(p);'

# SCHEMA-086, SCHEMA-087, SCHEMA-088. The integers as differences of pairs:
# three equivalence claims, one independence claim per quotient parameter of
# each lift, and the four Laws, which read equality as the relation.
accept difference 11 <<CPP
$diff
@lift amount(Diff p) : @Z = fst(p) - snd(p);
@lift negate(Diff p) : Diff = pair(snd(p), fst(p));
@lift plus(Diff p, Diff q) : Diff = pair(fst(p) + fst(q), snd(p) + snd(q));
law same(Diff a, Diff b) expects(a == b) proves(amount(a) == amount(b));
law commutes(Diff a, Diff b) proves(plus(a, b) == plus(b, a));
law negation(Diff a) proves(amount(negate(a)) == @Z(0) - amount(a));
law reflexive(Diff a) proves(a == a);
CPP

# SCHEMA-086. Functions equal at every argument, over a function carrier. The
# claims are read structurally and the last Law numerically.
accept extensional 6 <<'CPP'
@quotient Ext(@Fn<@N,@Z> f, @Fn<@N,@Z> g) = forall(@N k){f(k) == g(k)};
@lift head(Ext f) : @Z = f(@N(0));
law heads(Ext a, Ext b) expects(a == b) proves(head(a) == head(b));
law shifted(Ext a, Ext b) expects(a == b) proves(head(a) + @Z(1) == head(b) + @Z(1));
CPP
grep -Fq '(law 0 (context 0 (quot 0) (quot 0))' extensional.ev
grep -Fq '(numeric 0 (context 0 (quot 0) (quot 0))' extensional.ev

# SCHEMA-012, SCHEMA-086. A scalar carrier with a quantified relation makes
# a typed quotient, not a scalar one. A quantifier binds its values, because the
# carrier is an ordinary value type.
accept pointwise 7 <<'CPP'
@quotient Pointwise(@Z x, @Z y) = forall(@N k){x + toInt(k) == y + toInt(k)};
law flipped(Pointwise a, Pointwise b) expects(a == b) proves(b == a);
law everywhere(Pointwise a, Pointwise b) expects(h : forall(Pointwise c){c == a}) proves(b == a);
law turned(Pointwise a) proves(forall(Pointwise c){c == a ==> a == c});
law witnessed(Pointwise a, Pointwise w) expects(h : a == w) proves(exists(Pointwise c){a == c});
CPP

# SCHEMA-096. A claim is proven by the earlier Law that has its statement:
# the certificate cuts the claim over that Law alone. Of the five claims of the
# rational numbers that take a written Law each takes another one, `explain`
# names it, and later Laws cite the claims by name. Importing the interface of
# the unit proves the same obligations.
taken() {
    grep -oE '\(cut 0 \(assumption 0\) \(lemma [0-9]+ \(d[0-9a-f]{64} 0\)\)\)' "$1.ev" |
        sed 's/^(cut 0 (assumption 0) (lemma \([0-9]*\) .*/\1/'
}
explained() {
    local name=$1 claim=$2 prior=$3 id
    id=$(sed -n "s/^PROVEN obligation typed:\([0-9a-f]\{16\}\)[0-9a-f]*: law proposition '$claim' .*/\1/p" "$name.log")
    "$cppl" explain -std=c++20 -fsyntax-only "$name.cpp" --cppl-obligation="$id" > "$claim.txt"
    grep -Fq "the claim is that " "$claim.txt"
    grep -Fq "the earlier Law '$prior' proves it (SCHEMA-096)" "$claim.txt"
}
accept rational 64 < "$2/typed_quotient_rational.cpp"
test "$(taken rational | wc -l)" -eq 5
test "$(taken rational | sort -u | wc -l)" -eq 5
explained rational FractionTransitive crossTransitive
explained rational plusIndependent sumLeft
explained rational plusIndependent2 sumRight
explained rational lessIndependent beforeLeft
explained rational lessIndependent2 beforeRight
"$cppl" -std=c++20 -c rational.cpp -o rational.o --cppl-emit-interface=rational.cppli
"$cppl" -std=c++20 -fsyntax-only rational.cpp --cppl-import-interface=rational.cppli --cppl-emit-evidence=imported.ev
grep -Fq 'typed Law imported from' imported.ev
"$recheck" imported.ev > imported.log
grep -Fq '64 proven assumption-free, 0 proven relative to trusted premises, 0 trusted, 0 rejected of 64 obligations,' imported.log

# SCHEMA-096. The names of parameters, premises and bound variables and the
# definitions that a Law uses are no part of its statement, and of two Laws
# with the statement of a claim the first proves it: `DiffTransitive` takes the
# third Law of the unit and `ExtSymmetric` the fifth. A Law with one parameter
# more or with another conclusion does not prove `DiffSymmetric`, which the
# automation proves.
accept spelled 12 <<'CPP'
@def related(@Sigma(@Z m){@Z} u, @Sigma(@Z m){@Z} v) : @Prop = fst(u) + snd(v) == fst(v) + snd(u);
law widened(@Sigma(@Z m){@Z} u, @Sigma(@Z m){@Z} v, @Z further)
    expects (h : related(u, v))
    proves (related(v, u));
law unturned(@Sigma(@Z m){@Z} u, @Sigma(@Z m){@Z} v)
    expects (h : related(u, v))
    proves (related(u, v));
law onward(@Sigma(@Z m){@Z} u, @Sigma(@Z m){@Z} v, @Sigma(@Z m){@Z} w)
    expects (related(u, v), h : related(v, w))
    proves (related(u, w));
law again(@Sigma(@Z m){@Z} u, @Sigma(@Z m){@Z} v, @Sigma(@Z m){@Z} w)
    expects (g : related(u, v), related(v, w))
    proves (related(u, w))
{
    exact onward(u, v, w);
}
law mirrored(@Fn<@N,@Z> a, @Fn<@N,@Z> b)
    expects (h : forall(@N i){a(i) == b(i)})
    proves (forall(@N j){b(j) == a(j)});
@quotient Diff(@Sigma(@Z n){@Z} p, @Sigma(@Z n){@Z} q) = fst(p) + snd(q) == fst(q) + snd(p);
@quotient Ext(@Fn<@N,@Z> f, @Fn<@N,@Z> g) = forall(@N k){f(k) == g(k)};
law self(Diff a, Ext b) proves (a == a && b == b);
CPP
test "$(taken spelled | tr '\n' ' ')" = '2 4 '

# SCHEMA-040. Only the names of the claims are taken: a Law in a namespace, or
# with a name that merely begins like a claim's, stands beside them.
accept beside 11 <<CPP
$diff
@lift plus(Diff p, Diff q) : Diff = pair(fst(p) + fst(q), snd(p) + snd(q));
namespace elsewhere {
law plusIndependent(int x) proves (x == x);
law DiffTransitive(int x) proves (x == x);
} // namespace elsewhere
law plusIndependent3(@Z x) proves (x == x);
law plusIndependentOfOrder(Diff a, Diff b) proves (plus(a, b) == plus(b, a));
law DiffTransitivity(Diff a, Diff b, Diff c) expects (g : a == b, h : b == c) proves (a == c)
{
    exact DiffTransitive(a, b, c);
}
law DiffTurned(Diff a, Diff b) expects (g : a == b) proves (b == a);
CPP

# SCHEMA-077, SCHEMA-091. A binding about quotient values that writes no
# proposition, and a fact at a lift that the automation does not try, are claims
# over the carriers. The last claim of each Law is the Law as it is written, over
# its quotients, and an importer proves the same claims.
accept bindings 52 < "$2/typed_quotient_bindings.cpp"
for name in turned chained back counted carried around within reached lifted owed beside; do
    grep -E "law proposition [0-9]+:$name " bindings.ev > claims.txt
    tail -n 1 claims.txt | { grep -qE '\(law 0 \(context 0 (\(prop 0\) )?\(quot 0\)' && cat > /dev/null; }
done
grep -E 'law proposition [0-9]+:lifted ' bindings.ev > claims.txt
head -n 1 claims.txt | { grep -Fq '(law 0 (context 0 (seq 0 (integer 0)) (integer 0)' && cat > /dev/null; }
"$cppl" -std=c++20 -c bindings.cpp -o bindings.o --cppl-emit-interface=bindings.cppli
"$cppl" -std=c++20 -fsyntax-only bindings.cpp --cppl-import-interface=bindings.cppli --cppl-emit-evidence=imported.ev
grep -Fq 'typed Law imported from' imported.ev
"$recheck" imported.ev > imported.log
grep -Fq '52 proven assumption-free, 0 proven relative to trusted premises, 0 trusted, 0 rejected of 52 obligations,' imported.log

# SCHEMA-086, SCHEMA-087. A Law observes a value of a quotient by a lift, and
# calls, matches and measures values of the carriers.
accept observations 22 < "$2/typed_quotient_observations.cpp"

# SCHEMA-077, SCHEMA-085, SCHEMA-087. The body of a definition or lift and a
# term of evidence build collections from the carrier value of a quotient, and
# the Laws are stated over the quotients.
accept constructions 62 < "$2/typed_quotient_constructions.cpp"
for name in additive commutes image at_law at_fact named; do
    grep -E "law proposition [0-9]+:$name " constructions.ev > claims.txt
    tail -n 1 claims.txt | { grep -qE '\((law|numeric) 0 \(context 0 \(quot [0-9]+\) \(quot [0-9]+\)' && cat > /dev/null; }
done

# SCHEMA-086. A value of a quotient is observed only by its lifts and by
# equality: a projection of its carrier would tell equal values apart.
refuse observed 'a value of a quotient is observed only by its lifts and by equality (SCHEMA-086)' <<CPP
$diff
law leak(Diff a, Diff b) expects(a == b) proves(fst(a) == fst(b));
CPP

# SCHEMA-087. A lift that does not respect the relation fails its
# independence claim, which is never assumed.
refuse dependent "law 'firstIndependent' is not proven" <<CPP
$diff
@lift first(Diff p) : @Z = fst(p);
law leak(Diff a, Diff b) expects(a == b) proves(first(a) == first(b));
CPP

# SCHEMA-086. A relation that is not transitive is no equivalence.
refuse near "law 'NearTransitive' is not proven" <<'CPP'
@quotient Near(@Fn<@N,@Z> f, @Fn<@N,@Z> g) = f(@N(0)) - g(@N(0)) <= @Z(1) && g(@N(0)) - f(@N(0)) <= @Z(1);
law self(Near a) proves(a == a);
CPP

# SCHEMA-086. A quotient is a type and appears only where SCHEMA-086 admits it.
refuse sequence "a quotient type is admitted only as the type of a Law or lift parameter, of a variable quantified in a Law's statement and of a definition result (SCHEMA-086)" <<CPP
$diff
law sequence(@Seq<Diff> s) proves(s == s);
CPP
refuse applied 'a quotient is a type; a value of it is a parameter or the result of a definition or lift (SCHEMA-086)' <<CPP
$diff
law applied(@Z x) proves(Diff(x, x) == Diff(x, x));
CPP
refuse named "unknown typed Law binder at 'Diff'" <<CPP
$diff
law named(@Z x) proves(Diff == Diff);
CPP
refuse carriers 'a quotient declares two values of one carrier (SCHEMA-086)' <<'CPP'
@quotient Mixed(@Fn<@N,@Z> f, @Fn<@Z,@Z> g) = f(@N(0)) == g(@Z(0));
CPP
