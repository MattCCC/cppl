#!/usr/bin/env bash
# The productions of docs/GRAMMAR.md written as whole programs. Each accepted
# program compiles in every target standard, its evidence rechecks with every
# obligation proven, and it runs. Each refused spelling fails with its own
# diagnostic at the position of the construct, never with a C++ parse error
# that stands in for the rule.
# SPEC: REFINE-016, DEP-006, DEP-007, FORALL-003, CONTRACT-004, SCHEMA-008,
# SPEC: SCHEMA-016, SCHEMA-018, SCHEMA-001, SCHEMA-002, SCHEMA-003, SCHEMA-004,
# SPEC: SCHEMA-005, SCHEMA-006, SCHEMA-007, SCHEMA-010, SCHEMA-012, SCHEMA-021,
# SPEC: SCHEMA-023, SCHEMA-024, SCHEMA-027, SCHEMA-028, SCHEMA-034, SCHEMA-035,
# SPEC: CASE-011, LOOP-004, GHOST-001, UNSAFE-001, PROOF-017, PROOF-018, PROOF-019,
# SPEC: MEM-028, MEM-031, VERIFIED-038, VERIFIED-046, CONTRACT-024, COLLECTION-002
set -euo pipefail

CPPL="$1"
WORK="$3"
RECHECK="$5"
mkdir -p "$WORK"
run=$(mktemp -d "$WORK/grammar.XXXXXX")
cd "$run"

fail() {
    echo "$1" >&2
    if [ -n "${2:-}" ]; then cat "$2" >&2; fi
    exit 1
}

# accept NAME COUNT: NAME.cpp compiles and links in each standard, every one of
# its COUNT obligations is proven assumption-free and the program exits 0.
accept() {
    local name=$1 count=$2 std
    for std in c++17 c++20 c++23; do
        "$CPPL" -std="$std" "$name.cpp" -o "$name.$std" --cppl-emit-evidence="$name.$std.ev" \
            > "$name.$std.log" 2>&1 || fail "$name was refused in $std" "$name.$std.log"
        "$RECHECK" "$name.$std.ev" > "$name.$std.report" 2>&1 || fail "$name did not recheck in $std" "$name.$std.report"
        grep -Fq "$count proven assumption-free, 0 proven relative to trusted premises, 0 trusted, 0 rejected of $count obligations" \
            "$name.$std.report" || fail "$name: not $count proven obligations in $std" "$name.$std.report"
        "./$name.$std" || fail "$name did not run in $std"
    done
}

# refuse NAME POSITION MESSAGE: NAME.cpp is refused in each standard, without
# an object, with MESSAGE reported at NAME.cpp:POSITION.
refuse() {
    local name=$1 position=$2 message=$3 std
    for std in c++17 c++20 c++23; do
        if "$CPPL" -std="$std" -c "$name.cpp" -o "$name.$std.o" > "$name.$std.log" 2>&1; then
            fail "$name was accepted in $std" "$name.$std.log"
        fi
        test ! -e "$name.$std.o" || fail "$name left an object in $std"
        grep -F "$name.cpp:$position: error" "$name.$std.log" | { grep -Fq "$message" && cat > /dev/null; } ||
            fail "$name: expected '$message' at $position in $std" "$name.$std.log"
    done
}

# GRAMMAR 16 and 28, DEP-006: an index family whose index and carrier are
# spelled through a qualified type is symbolic over an earlier quantifier
# binder, a Law parameter and a by-value parameter of a verified function.
cat > qualified_index.cpp <<'CPP'
#include <cstddef>
type Index(std::size_t n) = std::size_t where (self < n);
law quantified(unsigned x) proves (forall (std::size_t n, Index<n> i) { i < n });
law nested(unsigned x) proves (forall (std::size_t n) { forall (Index<n> i) { i < n } });
law parameter(std::size_t n, Index<n> i) proves (i < n);
verified std::size_t within(const std::size_t n, const Index<n> i)
    ensures (result < n)
{
    return i;
}
int main() { return within(4u, 3u) == 3u ? 0 : 1; }
CPP
accept qualified_index 4

# The membership a symbolic index gives is exactly the predicate, never more.
cat > qualified_index_wrong.cpp <<'CPP'
#include <cstddef>
type Index(std::size_t n) = std::size_t where (self < n);
law wrong(std::size_t n) proves (forall (Index<n> i) { i + 1u < n });
CPP
refuse qualified_index_wrong 3:5 "law 'wrong' is not proven"

# A carrier that does name an index differs per index (REFINE-016, DEP-007).
# The refusal names the index where the base type uses it, however many other
# names the base shares with the index declarations, and whether the family is
# applied at a constant or at a symbolic index.
cat > dependent_carrier.cpp <<'CPP'
#include <array>
#include <cstddef>
type Row(std::size_t n) = std::array<int, n> where (true);
law rows(std::size_t n) proves (forall (Row<n> r) { true });
CPP
refuse dependent_carrier 3:43 "refinement type 'Row': its base type names the index 'n'"
cat > dependent_carrier_constant.cpp <<'CPP'
#include <cstddef>
template <std::size_t k> struct Cells { std::size_t size = k; };
type Grid(std::size_t rows, std::size_t columns) = Cells<rows * columns> where (self.size == rows * columns);
law cells(Grid<2, 3> g) proves (g.size == 6u);
CPP
refuse dependent_carrier_constant 3:58 "refinement type 'Grid': its base type names the index 'rows'"

# Such a refusal is the one error: the refinement types after the family, and a
# validation of one of them, are read as they are without it.
cat > refused_family_first.cpp <<'CPP'
#include <cstddef>
template <std::size_t k> struct Cells { std::size_t size = k; };
type Row(std::size_t n) = Cells<n> where (self.size == n);
type Small = unsigned where (self < 5u);
verified unsigned checked(unsigned x)
    ensures (result < 5u)
{
    if (validate<Small>(x)) {
        return x;
    }
    return 0u;
}
CPP
refuse refused_family_first 3:33 "refinement type 'Row': its base type names the index 'n'"
for std in c++17 c++20 c++23; do
    [ "$(grep -c ': error' "refused_family_first.$std.log")" -eq 1 ] \
        || fail "refused_family_first has another error in $std" "refused_family_first.$std.log"
done

# An index may have no name, as a C++ parameter may. What it spells is a type,
# a keyword, an alias, a qualified name or an enumeration's, which the base type
# may spell too. An application gives it an argument all the same.
cat > unnamed_index.cpp <<'CPP'
#include <cstddef>
using Count = unsigned;
enum Color { red, blue };
type Low(unsigned) = unsigned where (self < 5u);
type Few(Count) = Count where (self < 6u);
type Tinted(enum Color) = enum Color where (self == red);
type Under(unsigned n, std::size_t) = unsigned where (self < n);
law low(Low<3u> i) proves (i < 5u);
law under(unsigned n, Under<n, 2u> i) proves (i < n);
verified unsigned kept(Low<3u> x)
    ensures (result < 5u)
{
    return x;
}
verified Count few(Few<3u> x)
    ensures (result < 6u)
{
    return x;
}
verified Color tinted(Tinted<blue> x)
    ensures (result == red)
{
    return x;
}
verified unsigned symbolic(const unsigned n, const Low<n> x)
    ensures (result < 5u)
{
    return x;
}
int main() {
    return kept(4u) + few(5u) + symbolic(9u, 2u) == 11u && tinted(red) == red ? 0 : 1;
}
CPP
accept unnamed_index 6
cat > unnamed_index_wrong.cpp <<'CPP'
type Low(unsigned) = unsigned where (self < 5u);
law wrong(Low<3u> i) proves (i < 3u);
CPP
refuse unnamed_index_wrong 2:5 "law 'wrong' is not proven"

# An index is one argument, however many commas its type holds, and its default
# argument is the family's own: `self`, which follows the indices, has none.
cat > counted_index.cpp <<'CPP'
template <class, class Second> struct Pair { using second = Second; };
type Below(Pair<int, unsigned>::second n) = unsigned where (self < n);
type Least(unsigned n, unsigned m = 3u) = unsigned where (self < n && self < m);
constexpr unsigned nine = 9u;
law below(unsigned n, Below<n> i) proves (i < n);
verified unsigned within(const unsigned n, const Below<n> i)
    ensures (result < n)
{
    return i;
}
verified unsigned given(const Least<nine> i)
    ensures (result < 3u)
{
    return i;
}
int main() { return within(4u, 3u) + given(2u) == 5u ? 0 : 1; }
CPP
accept counted_index 3

# An application that leaves an index to its default is a C++ type, whose other
# arguments are constants. The refusal of another names nothing that the unit
# does not write.
cat > left_out_index.cpp <<'CPP'
type Least(unsigned n, unsigned m = 3u) = unsigned where (self < n && self < m);
verified unsigned wrong(const unsigned n, const Least<n> i)
    ensures (result < n)
{
    return i;
}
CPP
refuse left_out_index 2:55 "non-type template argument is not a constant expression"
for std in c++17 c++20 c++23; do
    ! grep -q '__cppl_' "left_out_index.$std.log" \
        || fail "left_out_index names a generated function in $std" "left_out_index.$std.log"
done

# A template header names a parameter before its bounds, so the contract of the
# template is stated of each of its instantiations.
cat > named_bounds.cpp <<'CPP'
template <const int Table[2]>
verified int kept(int x)
    ensures (result == x)
{
    return x;
}
constexpr int table[2] = {1, 2};
int main() { return kept<table>(0); }
CPP
accept named_bounds 1

# GRAMMAR 3.1: a mathematical type closes its arguments before a defining
# `=` however tightly it is written, so `@Fin<n>= i` is `@Fin<n> = i`.
cat > closing_angle.cpp <<'CPP'
@def pick(@N n, @Fin<n> i) : @Fin<n>= i;
law picked(@N n, @Fin<n> i) proves(value(pick(n, i)) == value(i));
int main() { return 0; }
CPP
accept closing_angle 1

# GRAMMAR 3.1: `==>` is the implication and `<==>` the equivalence of a
# mathematical Law, in its premises and its conclusion; a false equivalence
# is refused.
cat > connectives.cpp <<'CPP'
law imply(@Prop P) proves(P ==> P);
law same(@Prop P, @Prop Q) proves((P <==> Q) ==> (Q <==> P));
law apart(@Prop P, @Prop Q) expects(P ==> Q, P) proves(Q);
int main() { return 0; }
CPP
accept connectives 3
cat > equivalence_wrong.cpp <<'CPP'
law apart(@Prop P, @Prop Q) proves(P <==> Q);
CPP
refuse equivalence_wrong 1:5 "mathematical declaration 'apart': typed Law is not proven"

# GRAMMAR 6: in a contract clause `->` is C++ member access, on either side of
# `==>`, so a member function's clauses reading `this->ready` are proven and
# the program runs.
cat > member_under_implication.cpp <<'CPP'
struct Cell {
    int ready;
    verified int peek() const
        expects (this->ready >= 0 ==> this->ready < 100)
        ensures (this->ready > 0 ==> result == this->ready)
    {
        if (ready > 0) {
            return ready;
        }
        return 0;
    }
};
int main() {
    Cell c{3};
    Cell z{0};
    return c.peek() == 3 && z.peek() == 0 ? 0 : 1;
}
CPP
accept member_under_implication 2

# GRAMMAR 3.1 and 6: a Law writes one `expects` per premise and a verified
# function repeats `expects` and `ensures`; every clause is a premise or a
# postcondition.
cat > repeated_clauses.cpp <<'CPP'
law two(@Prop P, @Prop Q) expects (P) expects (P ==> Q) proves (Q);
law gap(@N a, @N b) expects (a <= b) expects (b <= a) proves (a == b);
verified int clamp(int x)
    expects (x >= 0)
    expects (x <= 100)
    ensures (result >= 0)
    ensures (result <= 100)
{
    return x;
}
int main() {
    return clamp(5) == 5 ? 0 : 1;
}
CPP
accept repeated_clauses 3

# GRAMMAR 32, the resource contract of a precondition (MEM-028, MEM-031,
# VERIFIED-038, VERIFIED-046): sized and unsized `readable`/`writable`
# conjoined with predicates, inside parentheses and in an `expects` clause of
# its own after another one (CONTRACT-024), and the guarded capability
# in each spelling of its null test, `p == nullptr ||`, `nullptr == p ||` and
# `nullptr != p ==>`; callers pass their own capability and `nullptr`. A
# capability under any other connective is refused by name.
cat > resource_clauses.cpp <<'CPP'
verified void put(unsigned* p)
    expects (writable(p))
{
    *p = 7u;
}
verified unsigned copy_first(const unsigned* from, unsigned* to, unsigned n)
    expects (n > 1u && readable(from, n) && (writable(to, n)))
    ensures (result == result)
{
    const unsigned first = from[0u];
    to[1u] = first;
    put(to);
    return first;
}
verified void fill(unsigned* p, unsigned n)
    expects (n > 1u)
    expects (writable(p, n))
{
    p[1u] = 5u;
}
verified void clear_flag(bool* out)
    expects (out == nullptr || writable(out))
{
    if (out != nullptr) {
        *out = false;
    }
}
verified int odd_into(int value, bool* odd)
    expects (nullptr != odd ==> writable(odd))
    ensures (result == value)
{
    if (odd == nullptr) {
        return value;
    }
    *odd = value % 2 != 0;
    return value;
}
verified int peek(const int* p)
    expects (nullptr == p || readable(p))
    ensures (result == result)
{
    if (p == nullptr) {
        return 0;
    }
    return *p;
}
int main() {
    unsigned in[2] = {3u, 4u};
    unsigned out[2] = {0u, 0u};
    unsigned filled[2] = {0u, 0u};
    bool flag = true;
    bool odd = false;
    int v = 5;
    clear_flag(&flag);
    clear_flag(nullptr);
    fill(filled, 2u);
    const bool copied = copy_first(in, out, 2u) == 3u && out[0] == 7u && out[1] == 3u && filled[1] == 5u;
    const bool guarded = !flag && odd_into(3, &odd) == 3 && odd && odd_into(2, nullptr) == 2;
    return copied && guarded && peek(&v) == 5 && peek(nullptr) == 0 ? 0 : 1;
}
CPP
accept resource_clauses 18
cat > resource_nested.cpp <<'CPP'
verified void put(unsigned* p, bool b)
    expects (b ==> writable(p))
{
    if (b) {
        *p = 7u;
    }
}
CPP
refuse resource_nested 2:5 "a memory capability combines only with '&&'"

# GRAMMAR 3.1, every production of a mathematical unit in one program: each
# kind of declaration, structure fields, enumeration and chain constructors,
# a quotient and its lift, every type keyword with levels, indices and type
# arguments, named and unnamed premises, match arms, the operators from the
# conditional down to the unary ones, every atom (a lambda and a family as
# arguments, both quantifiers, `true`, `false`), calls with type and value
# arguments, and the collection literals with and without elements and
# without a type (SCHEMA-001 to SCHEMA-007, SCHEMA-010, SCHEMA-012, SCHEMA-016,
# SCHEMA-018, SCHEMA-021, SCHEMA-023, SCHEMA-024, SCHEMA-027, SCHEMA-028,
# COLLECTION-002).
cat > schema_unit.cpp <<'CPP'
@inductive Color { Red; Blue; }
@inductive Count { Zero; Succ(Count); }
@structure Ops(@Type T) { T e; @Fn<T,T,T> op; }
@def twice(@N n) : @N = n + n;
@def flip(Color c) : Color = match (c){ Red => Blue, Blue => Red };
@quotient Same(@Z x, @Z y) = x == y;
@lift successor(Same x) : @Z = x + @Z(1);
law units() proves (twice(@N(2)) == @N(4));
law arms(Color c) proves (flip(flip(c)) == c);
law counted(Count c) proves (Succ(c) == Succ(c));
law lift(Same x) proves (successor(x) == successor(x));
law precedence(@Prop P, @Prop Q, @Prop R)
    expects (p : P, Q || R)
    proves (P && (Q || R) ==> R || Q <==> true);
law order(@N a, @N b)
    expects (a <= b, b < a + @N(1))
    proves (a == b && !(a != b) && @Z(a) - @Z(b) * @Z(1) == -@Z(0));
law choice(@N a, @N b) proves ((a < b ? a : b) <= b);
law lifted(@Level u, @Type<u+1> T, T x) proves (x == x);
law neutral(@Type T, @Instance<Ops<T>> m, T x)
    expects (left : forall (T y) { m.op(m.e, y) == y })
    proves (m.op(m.e, x) == x);
law typed(@Type T, @Family<@N> F, @Seq<T> s, @Set<@Z> a, @Map<@N, @Z> f, @Fn<T, T, bool> r, @N n, F(n) v, T x)
    proves (size(s) == size(s) && (contains(a, @Z(1)) ==> true) && r(x, x) == r(x, x));
law indexed(@Family(@Type U, @N i){@Type} G, @N k, G(@N, k) y, @Sized<@Z, k + @N(1)> z, @Fin<k + @N(1)> j)
    proves (value(j) < k + @N(1));
law dependent(@Sigma(@N n){@Sized<@Z,n>} p, @Subtype(@N k){k < @N(3)} q, @Pi(@N k, @Sized<@Z,k> s){@N} g)
    proves (value(q) < @N(3) && size(snd(p)) == fst(p));
@def apply(@Type T, @Fn<T,T> g, T x) : T = g(x);
@def first(@Family<@N> F, @N n, F(n) v) : F(n) = v;
law atoms(@Type T, @Fn<T,T> f, T x)
    proves (exists (T y) { y == x } && !false && apply(T, lambda (T z){ f(z) }, x) == f(x));
law families(@N n, @Sized<@N,n> s)
    proves (first(family (@N k){ @Sized<@N,k> }, n, s) == s);
law literal(@Type T, T a, T b) proves (@Seq<T>{a, b}.size() == @N(2));
law keyless(@N k) proves (!contains(@Map<@N, @Z>{}, k));
law unlisted(@Set<@Z> a) proves (set_union(a, {}) == a);
int main() { return 0; }
CPP
accept schema_unit 21

# GRAMMAR 3.1, concrete Laws (SCHEMA-034, SCHEMA-035): every carrier, the
# concrete product with `/` and `%`, the observations, formal equality of a
# collection, both quantifiers, and repeated `expects` clauses.
cat > concrete_unit.cpp <<'CPP'
law ordered(@N a, @N b)
    expects (a < b)
    proves (@Z(a) < @Z(b) && a / @N(1) == a && a % @N(1) == @N(0));
law read(@Seq<@Seq<@Z>> m, @Set<@N> s, @Map<@N, bool> f, @N i)
    expects (i < size(m) && contains(s, i))
    proves (Eq<@Seq<@Z>>(at(m, i), at(m, i)) && contains(s, i));
law quantified(bool b)
    proves (forall (@Z y) { y == y } && (b || !b) && exists (@N k) { k == @N(0) });
law two(@N a, @N b)
    expects (a < b)
    expects (b < @N(10))
    proves (a / @N(1) < @N(10));
int main() { return 0; }
CPP
accept concrete_unit 5

# GRAMMAR 5.7, 8, 9, 13 and 14: a case omitted by contradiction (CASE-011),
# an `unsafe` function, a range-based for with its invariant (LOOP-004) and a
# ghost local (GHOST-001), in one program that runs.
cat > core_statements.cpp <<'CPP'
#include <array>
enum class Mode : int { on = 1, off = 2 };
law fixed(Mode m)
    expects (m == Mode::on)
    proves (Eq<bool>(m == Mode::on, true));
proof fixed_holds(Mode m)
    proves (fixed(m))
{
    assume is_on : m == Mode::on;
    cases m {
        Mode::on => {
            rewrite is_on;
            refl;
        }
        omit Mode::off by contradiction is_on;
        omit unnamed by contradiction is_on;
    }
}
unsafe int raw(const int* p) { return *p; }
verified unsigned largest(const std::array<unsigned, 3>& xs)
    ensures (result < 10u)
{
    unsigned best = 0u;
    for (unsigned x : xs)
        invariant (best < 10u)
    {
        if (x > best && x < 10u) {
            best = x;
        }
    }
    return best;
}
verified int kept(int x)
    ensures (result == x)
{
    ghost int seen = x;
    return x;
}
int main() {
    std::array<unsigned, 3> xs{1u, 7u, 3u};
    int v = 4;
    return largest(xs) == 7u && kept(2) == 2 && raw(&v) == 4 ? 0 : 1;
}
CPP
accept core_statements 13

# GRAMMAR 5.10, the four forms of `let` in a proof body (PROOF-017 to
# PROOF-019): a value binding, an inferred proof binding, a written one proved
# by a body, and the use of each; a body without a written proposition is
# refused at its `{`.
cat > let_forms.cpp <<'CPP'
pure unsigned identity(unsigned x) {
    return x;
}
law identity_at_zero(unsigned x)
    expects (x == 0u)
    proves (identity(x) == 0u);
proof identity_at_zero_holds(unsigned x)
    proves (identity_at_zero(x))
{
    assume h : x == 0u;
    rewrite h;
    refl;
}
law successor_at_zero(unsigned x)
    expects (x == 0u)
    proves (identity(x) + 1u == 1u);
proof successor_at_zero_holds(unsigned x)
    proves (successor_at_zero(x))
{
    assume h : x == 0u;
    let s : @Z = @Z(x) + 1;
    let z = identity_at_zero_holds(x);
    let w : identity(x) == 0u = {
        exact z;
    }
    rewrite w;
    refl;
}
int main() { return identity(0u) == 0u ? 0 : 1; }
CPP
accept let_forms 2
cat > let_body_unstated.cpp <<'CPP'
law same(unsigned x) proves (x == x);
proof same_holds(unsigned x)
    proves (same(x))
{
    let h = {
        refl;
    }
    exact h;
}
CPP
refuse let_body_unstated 5:13 "a binding proved by a body states the proposition it proves"

# GRAMMAR 50: a function clause written without its parentheses is refused
# at its word, wherever it stands among the clauses.
printf '%s\n' 'verified int f(int x) expects x > 0 { return x; }' > bare_expects.cpp
refuse bare_expects 1:23 "'expects' must be followed by a parenthesized specification expression"
printf '%s\n' 'verified int f(int x) ensures result == x { return x; }' > bare_ensures.cpp
refuse bare_ensures 1:23 "'ensures' must be followed by a parenthesized specification expression"
printf '%s\n' 'verified int f(int x) expects (x > 0) ensures result == x { return x; }' > bare_second.cpp
refuse bare_second 1:39 "'ensures' must be followed by a parenthesized specification expression"

# GRAMMAR 7 and 50: the modifiers are written `verified pure`. A type named
# `verified` after `pure` stays C++.
printf '%s\n' 'pure verified int f(int x) expects (x > 0) ensures (result == x) { return x; }' > pure_verified.cpp
refuse pure_verified 1:6 "'verified' follows 'pure': the modifiers are written 'verified pure'"
cat > pure_verified_type.cpp <<'CPP'
struct verified { int v; };
pure verified make(int x) { return {x}; }
int main() { return make(0).v; }
CPP
accept pure_verified_type 0

# SCHEMA-008, SCHEMA-018: an at-word of a mathematical declaration is refused
# by name outside one, a mathematical declaration stands only at namespace
# scope, a unit has no `@instantiate`, and a unit writing a mathematical
# declaration without a Law reaches the mathematical checker.
printf '%s\n' 'verified int f(int x) ensures (@Type == x) { return x; }' > binder_word.cpp
refuse binder_word 1:32 "'@Type' stands only in a mathematical declaration"
cat > block_definition.cpp <<'CPP'
void g() {
    @def one() : @N = @N(1);
}
CPP
refuse block_definition 2:5 "'@def' begins a mathematical declaration only at namespace scope"
cat > instantiate.cpp <<'CPP'
law base(@Type T, @Fn<T, T> f, T x) proves(f(x) == f(x));
@instantiate base(@N) as basen;
CPP
refuse instantiate 2:1 "a C++L unit has no '@instantiate': a mathematical Law is proven generally"
cat > definition_alone.cpp <<'CPP'
void g() {}
@def one() : @N = @N(1);
CPP
refuse definition_alone 2:1 "at least one Law is required"
