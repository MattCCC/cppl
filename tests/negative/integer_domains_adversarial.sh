#!/usr/bin/env bash
# SPEC: CXXTYPE-004, CXXTYPE-011, CXXTYPE-012, CXXTYPE-014, CONTRACT-001, CONTRACTCOMP-003
#
# The mathematical integers @Z and @N (RFC 0026), attacked. Each program claims
# what holds only if @Z of a machine expression were the exact value of its
# operands rather than the value the expression wraps to, if @Z division and
# remainder rounded toward negative infinity, if the most negative `long long`
# had a negation, if the core's 128-bit integers wrapped, or if an @N
# subtraction, an @N(x) or a divisor owed nothing where a short-circuit operator,
# an implication, a conditional, a quantifier, a loop invariant or an existential
# puts it. Each is refused with its exact diagnostics in C++17 and C++20, writes
# no program and is never described as proven. The true claims of the same
# functions are proven, hold when the program runs, and hold again when its
# erased program is built by Clang alone.
set -euo pipefail

CPPL="$1"
WORK="$3"
CLANG="$4"
mkdir -p "$WORK"
run=$(mktemp -d "$WORK/integer-domains-adversarial.XXXXXX")

fail() {
    echo "$1" >&2
    [ -z "${2:-}" ] || cat "$2" >&2
    exit 1
}

# refuse <name> <diagnostic>...: the program on standard input, refused in
# C++17 and C++20 with every diagnostic.
refuse() {
    local name="$1"
    shift
    {
        cat
        printf '\nint main() {\n    return 0;\n}\n'
    } > "$run/$name.cpp"
    local standard status diagnostic log
    for standard in c++17 c++20; do
        log="$run/$name.$standard.log"
        status=0
        "$CPPL" "-std=$standard" --cppl-trust-report "$run/$name.cpp" -o "$run/$name.$standard" > "$log" 2>&1 ||
            status=$?
        [ "$status" -ne 0 ] || fail "$name was accepted in $standard" "$log"
        [ ! -e "$run/$name.$standard" ] || fail "a program was produced for $name in $standard"
        if grep -qE "PROVEN|C\+\+L Trust Report" "$log"; then
            fail "$name was described as proven in $standard" "$log"
        fi
        for diagnostic in "$@"; do
            grep -qF -- "$diagnostic" "$log" || fail "$name was not refused in $standard with: $diagnostic" "$log"
        done
    done
}

# SPEC: CXXTYPE-005. A collection stores values, never reference bindings.
refuse nested_reference "a collection element cannot be a reference (SPEC.md CXXTYPE-005)" <<'CPP'
law unsupported(@Seq<@Seq<unsigned>&> s) proves (size(s) == size(s));
CPP
# SPEC: FORALL-001, EXISTS-001, CXXTYPE-005, DEP-009, PURE-008.
# The failed inner component is also reported under a quantified binder.
refuse void_member "parameter of type '@Seq<void>'" "no formal value model (SPEC.md CXXTYPE-005)" <<'CPP'
law voids(@Seq<void> s) proves (true);
CPP
refuse exists_member "quantifier binder type '@Map<" "@Seq<" "a collection element cannot be a reference (SPEC.md CXXTYPE-005)" <<'CPP'
law rejected() proves (exists (@Map<unsigned, @Seq<unsigned&>> m) { true });
CPP
refuse forall_guard "quantifier binder type '@Map<...>'" "FORALL-001, EXISTS-001" "DEP-009, PURE-008" <<'CPP'
type Below(unsigned x) = unsigned where (self < x);
verified pure constexpr unsigned limit(unsigned x) expects (x > 5u) ensures (result == x) { return x; }
law invalid() proves (forall (unsigned n, @Map<unsigned, @Seq<Below<limit(n)>>> m) { true });
CPP
for rejected in void_member exists_member forall_guard; do
    "$CPPL" prove --cppl-json -std=c++20 "$run/$rejected.cpp" > "$run/$rejected.json" 2> "$run/$rejected.err" &&
        fail "$rejected was accepted in JSON mode" "$run/$rejected.json"
    grep -Eq '@(Seq|Map)<' "$run/$rejected.json" || fail "missing source spelling" "$run/$rejected.json"
    if grep -Eq '\$(math|indexed|Seq|Set|Map)|__cppl_' "$run/$rejected.json" "$run/$rejected".c++*.log; then
        fail "projection name in $rejected" "$run/$rejected.json"
    fi
done
grep -Fq 'a collection element cannot be a reference (SPEC.md CXXTYPE-005)' "$run/exists_member.json"
grep -Fq 'DEP-009, PURE-008' "$run/forall_guard.json"

# SPEC: DEP-006, CXXTYPE-015. A nested symbolic bound cannot silently
# become a constant index or disappear from the collection's element type.
refuse symbolic_element "law 'indexed_wrong' is not proven" <<'CPP'
type Below(unsigned limit) = unsigned where (self < limit);
law indexed_wrong(unsigned n, @Map<unsigned, @Seq<Below<n>>> m)
    expects (contains(m, 0u) && size(at(m, 0u)) > 0)
    proves (at(at(m, 0u), 0) == n);
CPP
refuse narrow_element "law 'narrow' has a parameter of type '@Seq<...>'" \
    "an earlier integral binder with a value-preserving conversion (SPEC.md DEP-006, CXXTYPE-015)" <<'CPP'
type Small(unsigned char limit) = unsigned where (self < limit);
law narrow(unsigned n, @Seq<Small<n>> s) proves (size(s) == size(s));
CPP
# SPEC: DEP-009, ARITH-008. The original narrowing regression states
# a true Law. Require a proof of the unchanged claim, then check cases
# that distinguish the low byte from the original argument.
cat > "$run/narrow_then_widen.cpp" <<'CPP'
type Below(unsigned limit) = unsigned where (self < limit);
law changed(unsigned n, @Seq<Below<static_cast<unsigned>(static_cast<unsigned char>(n))>> s)
    expects (size(s) > 0)
    proves (at(s, 0) < n);
CPP
for standard in c++17 c++20 c++23 c++26; do
    "$CPPL" "-std=$standard" -fsyntax-only --cppl-trust-report "$run/narrow_then_widen.cpp" > "$run/narrow.report"
    grep -Eq '^Laws proven: +1$' "$run/narrow.report"
    grep -Eq '^  assumption-free: +1$' "$run/narrow.report"
done
refuse discarded_cast "law 'not_original' is not proven" "law 'not_signed' is not proven" <<'CPP'
type Same(unsigned limit) = unsigned where (self == limit);
law not_original(unsigned n, @Seq<Same<static_cast<unsigned>(static_cast<unsigned char>(n))>> s)
    expects (n == 256u && size(s) > 0)
    proves (at(s, 0) == n);
law not_signed(unsigned n, @Seq<Same<static_cast<unsigned>(static_cast<unsigned char>(n))>> s)
    expects (n == 255u && size(s) > 0)
    proves (at(s, 0) == 4294967295u);
CPP
refuse implicit_index_narrowing "a collection index must resolve to a representable constant" <<'CPP'
type Small(unsigned char limit) = unsigned where (self < limit);
law implicit_index(unsigned n, @Seq<Small<n + 1u>> s) proves (size(s) == size(s));
CPP
refuse false_cast_index "law 'not_the_bound' is not proven" <<'CPP'
type Below(unsigned limit) = unsigned where (self < limit);
law not_the_bound(unsigned short n, @Seq<Below<static_cast<unsigned>(n)>> s)
    expects (size(s) > 0)
    proves (at(s, 0) == n);
CPP
refuse mutable_element "a collection index must resolve to a representable constant" <<'CPP'
unsigned limit = 2;
type Below(unsigned n) = unsigned where (self < n);
law mutable_index(@Seq<Below<limit>> s) proves (size(s) == size(s));
CPP

# SPEC: PROP-001, CXXTYPE-009, CXXTYPE-010. No implicit model rule
# establishes correspondence or discharges a lookup's definedness.
# SPEC: CXXTYPE-017. The absence of a correspondence premise must prevent the read.
refuse unproved_model "law 'implicit_length' is not proven" "law 'implicit_read' is not proven" <<'CPP'
struct Header { unsigned length; };
law implicit_length(Header header, @Seq<unsigned> values)
    proves (@N(header.length) == size(values));
law implicit_read(Header header, @Seq<unsigned> values, @N i)
    expects (i < @N(header.length))
    proves (at(values, i) == at(values, i));
CPP

# SPEC: DEP-006, DEP-009, PURE-005, PURE-007, PURE-008, ARITH-011.
# Guards must survive, even when the argument is unused or the collection
# is empty. The later expects clause is unavailable at the binder.
refuse index_call_definedness "law 'ignored' is not proven" "law 'conditional' is not proven" \
    "law 'wrong_argument' is not proven" "law 'bad_wrapping' is not proven" <<'CPP'
type Below(unsigned limit) = unsigned where (self < limit);
pure unsigned first(unsigned x, unsigned unused) { return x; }
pure unsigned pick(bool take, unsigned x) { return take ? x : 1u; }
pure unsigned difference(unsigned x, unsigned y) { return y - x; }
pure unsigned successor(unsigned x) { return x + 1u; }
law ignored(unsigned n, @Seq<Below<first(n, 1u / n)>> s)
    expects (n > 0u)
    proves (size(s) == size(s));
law conditional(unsigned n, @Seq<Below<pick(false, 1u % n)>> s)
    proves (size(s) == size(s));
law wrong_argument(unsigned a, unsigned b, @Seq<Below<difference(a, b)>> s)
    expects (size(s) > 0)
    proves (at(s, 0) < a - b);
law bad_wrapping(unsigned a, @Seq<Below<successor(a)>> s)
    expects (size(s) > 0)
    proves (at(s, 0) < a);
CPP
refuse ordinary_index_call "a collection index must resolve to a representable constant" "DEP-009, PURE-008" <<'CPP'
type Below(unsigned limit) = unsigned where (self < limit);
unsigned ordinary(unsigned n) { return n; }
law no_definition(unsigned n, @Seq<Below<ordinary(n)>> s) proves (size(s) == size(s));
CPP
refuse guarded_index_call "a collection index must resolve to a representable constant" "DEP-009, PURE-008" <<'CPP'
type Below(unsigned limit) = unsigned where (self < limit);
verified pure unsigned limited(unsigned x) expects (x > 0u) ensures (result == x) { return x; }
law guarded(unsigned n, @Seq<Below<limited(n)>> s) proves (size(s) == size(s));
CPP
# SPEC: PURE-008, DEP-009, REFINE-015. A constexpr return value alone
# cannot justify the call at these arguments. Exercise both entry points
# to the interpreter and the nondependent Clang fallback independently.
refuse constexpr_collection_guard "A call must owe no precondition" "DEP-009, PURE-008" <<'CPP'
type Below(unsigned n) = unsigned where (self < n);
verified pure constexpr unsigned limit(unsigned x) expects (x > 5u) ensures (result == x) { return x; }
law invalid(@Seq<Below<limit(1u)>> s) proves (size(s) == size(s));
CPP
refuse constexpr_nested_guard "A call must owe no precondition" "DEP-009, PURE-008" <<'CPP'
type Below(unsigned n) = unsigned where (self < n);
verified pure constexpr unsigned limit(unsigned x) expects (x > 5u) ensures (result == x) { return x; }
constexpr unsigned wrapper(unsigned n) { return limit(n); }
law invalid(@Seq<Below<wrapper(1u)>> s) proves (size(s) == size(s));
CPP
refuse constexpr_alias_guard "a constant refinement index cannot discharge a call precondition" "PURE-008, DEP-009" <<'CPP'
type Below(unsigned n) = unsigned where (self < n);
verified pure constexpr unsigned limit(unsigned x) expects (x > 5u) ensures (result == x) { return x; }
constexpr unsigned wrapper(unsigned n) { return limit(n); }
template<unsigned N, unsigned B = wrapper(N)> using Bound = Below<B>;
verified unsigned invalid(Bound<1u> n) ensures (result < 1u) { return n; }
CPP
refuse constexpr_direct_guard "a constant refinement index cannot discharge a call precondition" "PURE-008, DEP-009" <<'CPP'
type Below(unsigned n) = unsigned where (self < n);
verified pure constexpr unsigned limit(unsigned x) expects (x > 5u) ensures (result == x) { return x; }
verified unsigned invalid(Below<limit(1u)> n) ensures (result < 1u) { return n; }
CPP
refuse constexpr_pointer_guard "a constant refinement index cannot discharge a call precondition" "PURE-008, DEP-009" <<'CPP'
type Below(unsigned n) = unsigned where (self < n);
verified pure constexpr unsigned limit(unsigned x) expects (x > 5u) ensures (result == x) { return x; }
constexpr auto indirect = &limit;
verified unsigned invalid(Below<indirect(1u)> n) ensures (result < 1u) { return n; }
CPP
refuse constexpr_template_guard "a constant refinement index cannot discharge a call precondition" "PURE-008, DEP-009" <<'CPP'
type Below(unsigned n) = unsigned where (self < n);
verified pure constexpr unsigned limit(unsigned x) expects (x > 5u) ensures (result == x) { return x; }
template<class T> constexpr unsigned wrapper(T x) { return limit(x); }
verified unsigned invalid(Below<wrapper(1u)> n) ensures (result < 1u) { return n; }
CPP
refuse constexpr_branch_guard "a constant refinement index cannot discharge a call precondition" "PURE-008, DEP-009" <<'CPP'
type Below(unsigned n) = unsigned where (self < n);
verified pure constexpr unsigned limit(unsigned x) expects (x > 5u) ensures (result == x) { return x; }
constexpr unsigned choose(unsigned n) { return n < 5u ? n : limit(n); }
verified unsigned invalid(Below<choose(5u)> n) ensures (result < 5u) { return n; }
CPP
refuse constexpr_refined_guard "A call must owe no precondition" "DEP-009, PURE-008" <<'CPP'
type Below(unsigned n) = unsigned where (self < n);
type Positive = unsigned where (self > 1u);
using Input = Positive;
verified pure constexpr unsigned limit(Input x) ensures (result == x) { return x; }
law invalid(@Seq<Below<limit(1u)>> s) proves (size(s) == size(s));
CPP
refuse constexpr_dependent_guard "A call must owe no precondition" "DEP-009, PURE-008" <<'CPP'
type Below(unsigned n) = unsigned where (self < n);
verified pure constexpr unsigned limit(const unsigned n, const Below<n> p) ensures (result == n) { return n; }
law invalid(@Seq<Below<limit(1u, 2u)>> s) proves (size(s) == size(s));
CPP
# Calling a partial definition on a nonzero argument does not make it
# an unconditional definition. Even a discarded argument must be checked.
refuse partial_index_body "a collection index requires a total pure definition" "ARITH-011" <<'CPP'
type Below(unsigned limit) = unsigned where (self < limit);
pure unsigned division(unsigned n) { return 9u / n; }
law partial_called_safely(unsigned n, @Seq<Below<division(n | 1u)>> s)
    proves (size(s) == size(s));
CPP
refuse partial_index_unused "a collection index requires a total pure definition" "ARITH-011" <<'CPP'
type Below(unsigned limit) = unsigned where (self < limit);
pure unsigned division(unsigned n) { return 9u / n; }
pure unsigned first(unsigned x, unsigned) { return x; }
law dropped_partial(unsigned n, @Seq<Below<first(n, division(3u))>> s)
    proves (size(s) == size(s));
CPP

# SPEC: DEP-006, DEP-007, ARITH-006, ARITH-007. A binder owes
# definedness before the Law's own expects clause or membership premise.
# SPEC: DEP-009. The body's later assumptions cannot make the bound defined.
refuse computed_domain "law 'division' is not proven" "law 'signed_overflow' is not proven" \
    "law 'wrong_add' is not proven" "law 'empty_divisor' is not proven" \
    "law 'wrapped_difference' is not proven" "law 'captured' is not proven" <<'CPP'
type Below(unsigned limit) = unsigned where (self < limit);
type SignedBelow(int limit) = int where (self < limit);
law division(unsigned n, @Seq<Below<7u / n>> s)
    expects (n > 0u)
    proves (size(s) == size(s));
law signed_overflow(int n, @Seq<SignedBelow<n + 1>> s)
    proves (size(s) == size(s));
law wrong_add(unsigned n, @Seq<Below<n + 1u>> s)
    expects (size(s) > 0)
    proves (at(s, 0) < n);
law empty_divisor(unsigned n, @Seq<unsigned> s)
    expects (size(s) == 0)
    proves (Eq<@Seq<Below<1u % n>>>(s, s));
law wrapped_difference(unsigned n, @Seq<Below<n - 1u>> s)
    expects (size(s) > 0)
    proves (at(s, 0) < n);
law captured(unsigned n, @Seq<Below<n + 2u>> s)
    proves (forall (unsigned n, @N i) { i < size(s) ==> at(s, i) < n + 2u });
CPP

# SPEC: DEP-009, ARITH-005, EXPR-010. A count must be in range when
# the component type is formed, before any lookup or later precondition.
refuse index_shift "law 'left_count' is not proven" "law 'right_count' is not proven" \
    "law 'wrong_direction' is not proven" <<'CPP'
type Below(unsigned limit) = unsigned where (self < limit);
law left_count(unsigned n, @Seq<Below<(1u << n)>> s)
    expects (n < 32u)
    proves (size(s) == size(s));
law right_count(int n, @Map<unsigned, Below<(8u >> n)>> m)
    proves (contains(m, 0u) == contains(m, 0u));
law wrong_direction(unsigned n, @Seq<Below<(n << 1)>> s)
    expects (size(s) > 0)
    proves (at(s, 0) < (n >> 1));
CPP

# C++17 must check the left operand, even for an empty sequence.
# C++20, C++23 and C++26 allow every signed operand for these counts.
cat > "$run/signed_shift.cpp" <<'CPP'
type Below(int limit) = int where (self < limit);
law left_shift(int n, @Seq<Below<(n << 1)>> s)
    proves (size(s) == size(s));
law right_shift(int n, @Seq<Below<(n >> 1)>> s)
    proves (size(s) == size(s));
CPP
if "$CPPL" -std=c++17 -fsyntax-only "$run/signed_shift.cpp" > "$run/signed_shift.log" 2>&1; then
    fail 'C++17 signed shifts lacked operand obligations'
fi
for law in left_shift right_shift; do
    grep -Fq "law '$law' is not proven" "$run/signed_shift.log" || fail "$law" "$run/signed_shift.log"
done
for mode in c++20 c++23 c++26; do
    "$CPPL" "-std=$mode" -fsyntax-only --cppl-trust-report "$run/signed_shift.cpp" > "$run/signed_shift.report"
    grep -Eq '^Laws proven: +2$' "$run/signed_shift.report"
    grep -Eq '^  assumption-free: +2$' "$run/signed_shift.report"
done

# SPEC: DEP-006. Neither absence of a lookup nor an undefined binder
# in an implication can discharge a refinement on the index itself.
refuse index_domain "law 'missing' is not proven" "law 'too_large' is not proven" \
    "law 'hidden_some' is not proven" "law 'hidden_every' is not proven" "law 'empty_eq' is not proven" <<'CPP'
type Small = unsigned where (self <= 10u);
type Bound(Small n) = unsigned where (self <= n);
law missing(unsigned n, @Seq<Bound<n>> s) proves (size(s) == size(s));
law too_large(@Seq<Bound<11u>> s) proves (size(s) == size(s));
law hidden_some(unsigned n)
    proves ((exists (@Seq<Bound<n>> s) { size(s) == size(s) }) ==> n <= 10u);
law hidden_every(unsigned n)
    proves ((forall (@Seq<Bound<n>> s) { size(s) == size(s) }) ==> n <= 10u);
law empty_eq(unsigned n, @Seq<unsigned> s)
    expects (size(s) == 0)
    proves (Eq<@Seq<Bound<n>>>(s, s));
CPP

# SPEC: CXXTYPE-004
# @Z(x) is the exact value of the machine value x, after C++ computed it.

# `x + 1u` wraps to 0 at the largest `unsigned`; @Z of the result is not @Z(x)
# + 1.
refuse wrapped_sum \
    "verified function 'successor' does not satisfy its contract" <<'CPP'
verified unsigned successor(unsigned x)
    ensures (@Z(result) == @Z(x) + 1)
{
    return x + 1u;
}
CPP

# @Z of a machine sum is the wrapped sum, in a postcondition too.
refuse wrapped_operand \
    "verified function 'successor' does not satisfy its contract" <<'CPP'
verified unsigned successor(unsigned x)
    ensures (@Z(x + 1u) == @Z(x) + 1)
{
    return x + 1u;
}
CPP

# `x * x` wraps at 65536.
refuse wrapped_product \
    "verified function 'square' does not satisfy its contract" <<'CPP'
verified unsigned square(unsigned x)
    ensures (@Z(result) == @Z(x) * @Z(x))
{
    return x * x;
}
CPP

# `-x` of an `unsigned` is 2^32 - x.
refuse wrapped_negation \
    "verified function 'negate' does not satisfy its contract" <<'CPP'
verified unsigned negate(unsigned x)
    expects (x > 0u)
    ensures (@Z(result) == -@Z(x))
{
    return -x;
}
CPP

# `signed char` -1 widens to -1, not 255.
refuse signed_char_value \
    "return path 'probe path 1' does not satisfy its contract" <<'CPP'
verified int widen(signed char c)
    ensures (@Z(result) == @Z(c))
{
    return c;
}

verified int probe()
    ensures (result == 255)
{
    return widen(static_cast<signed char>(-1));
}
CPP

# SPEC: CXXTYPE-011
# Division and remainder truncate toward zero, as C++'s do.

# @Z division truncates toward zero: -7 / 2 is -3.
refuse floor_quotient \
    "verified function 'quotient' does not satisfy its contract" <<'CPP'
verified int quotient(int x)
    expects (x == -7)
    ensures (@Z(result) == @Z(x) / 2)
{
    return -4;
}
CPP

# The remainder takes the dividend's sign: -7 % 2 is -1.
refuse floor_remainder \
    "verified function 'remainder' does not satisfy its contract" <<'CPP'
verified int remainder(int x)
    expects (x == -7)
    ensures (@Z(result) == @Z(x) % 2)
{
    return 1;
}
CPP

# And 7 % -2 is 1.
refuse divisor_sign_remainder \
    "verified function 'remainder' does not satisfy its contract" <<'CPP'
verified int remainder(int x)
    expects (x == 7)
    ensures (@Z(result) == @Z(x) % -2)
{
    return -1;
}
CPP

# SPEC: CXXTYPE-005, CXXTYPE-006, CXXTYPE-012, ARITH-008. The signs
# inside explicit conversions are C++ operations. A mathematical literal
# operand or key instead receives the sign at the domain's exact width.
refuse machine_unsigned_negation "law 'not_negative' is not proven" <<'CPP'
law not_negative() proves (@Z(-1u) < 0);
CPP
refuse machine_unsigned_equivalence "law 'same_value' is not proven" <<'CPP'
law same_value() proves (@Z(-1u) != @Z(0u - 1u));
CPP
refuse machine_unsigned_contract "does not satisfy its contract" <<'CPP'
verified int false_postcondition()
    ensures (@Z(result) == @Z(-1u))
{
    return -1;
}
CPP
refuse mathematical_negation "law 'negative_is_positive' is not proven" <<'CPP'
law negative_is_positive() proves (@Z(1) == -18446744073709551615ull);
CPP
refuse mathematical_key "a negative value is not a valid @N literal" <<'CPP'
law negative_key(@Set<@N> s) proves (contains(s, -18446744073709551615ull) == contains(s, 1));
CPP
refuse unsigned_high_bit "law 'wrapped_at_sign' is not proven" <<'CPP'
law wrapped_at_sign() proves (@Z(0) > 9223372036854775808ull);
CPP

# The most negative `long long` has no negation, whatever @Z says of it.
refuse least_negation \
    "call-site precondition for 'probe -> negate' is not proven" <<'CPP'
verified long long negate(long long x)
    expects (x > -9223372036854775807 - 1)
    ensures (@Z(result) == -@Z(x))
{
    return -x;
}

verified long long probe()
    ensures (@Z(result) == 9223372036854775807)
{
    return negate(-9223372036854775807 - 1);
}
CPP

# SPEC: CXXTYPE-014
# The core's integers stop at magnitude 2^127 - 1.

# (2^64 - 1)^2 * 2 passes 2^127: the check is rejected, never wrapped to a
# negative value.
refuse wrapped_fold \
    "law 'big' is not proven" <<'CPP'
law big()
    proves (@Z(18446744073709551615ull) * @Z(18446744073709551615ull) * 2 < 0);
CPP

# Nor is (2^64 - 1)^3 wrapped to 0.
refuse wrapped_cube \
    "law 'big' is not proven" <<'CPP'
law big()
    proves (@Z(18446744073709551615ull) * @Z(18446744073709551615ull) * @Z(18446744073709551615ull) == 0);
CPP

# Nor a coefficient past 2^127 wrapped to a contradiction.
refuse wrapped_coefficients \
    "law 'big' is not proven" <<'CPP'
law big()
    proves (forall (@Z a, @Z b) { a * 9223372036854775807 * 9223372036854775807 + b * 4 == 1 ==> false });
CPP

# SPEC: CXXTYPE-012, CXXTYPE-011
# @N owes that each value it forms is a natural number.

# @N subtraction owes `b <= a`; it is not a natural number otherwise.
refuse natural_difference \
    "law 'difference' is not proven" <<'CPP'
law difference()
    proves (forall (@N a, @N b) { a - b >= 0 });
CPP

# Nor does @N membership make one natural number never less than another.
refuse natural_order \
    "law 'order' is not proven" <<'CPP'
law order()
    proves (forall (@N a, @N b) { a < b ==> false });
CPP

# @N(z) owes 0 <= z.
refuse natural_conversion \
    "law 'conversion' is not proven" <<'CPP'
law conversion()
    proves (forall (@Z z) { @N(z) >= 0 });
CPP

# No natural number is -1.
refuse natural_witness \
    "law 'witness' is not proven" <<'CPP'
law witness()
    proves (exists (@N n) { @Z(n) + 1 == 0 });
CPP

# @N and @Z division owe a nonzero divisor.
refuse natural_divisor \
    "law 'quotient' is not proven" <<'CPP'
law quotient()
    proves (forall (@N n) { n / 0 == 0 });
CPP

# So does @Z remainder.
refuse integer_divisor \
    "law 'remainder' is not proven" <<'CPP'
law remainder()
    proves (forall (@Z z) { z % 0 == z });
CPP

# SPEC: CXXTYPE-012, CONTRACT-001, CONTRACTCOMP-003
# Where an owed natural or divisor sits in a contract, and who owes it.

# A precondition's left disjunct owes its @N subtraction at the call even
# where the right disjunct holds, since the callee relies on it.
refuse short_circuit_caller \
    "call-site precondition for 'g -> f' is not proven" \
    "verified function 'g' does not satisfy its contract" <<'CPP'
verified unsigned f(unsigned x, unsigned y)
    expects (@N(x) - @N(y) >= 0 || x < y)
    ensures (result >= y)
{
    return x;
}

verified unsigned g()
    ensures (result >= 5u)
{
    return f(1u, 5u);
}
CPP

# So does an @N(x) there.
refuse conversion_caller \
    "call-site precondition for 'g -> f' is not proven" \
    "verified function 'g' does not satisfy its contract" <<'CPP'
verified int f(int x)
    expects (@N(x) >= 0 || x < 0)
    ensures (result >= 0)
{
    return x;
}

verified int g()
    ensures (result >= 0)
{
    return f(-3);
}
CPP

# A subtraction guarded by `x < y ||` owes nothing, so the callee may not rely
# on it.
refuse guarded_callee \
    "verified function 'f' does not satisfy its contract" <<'CPP'
verified unsigned f(unsigned x, unsigned y)
    expects (x < y || @N(x) - @N(y) >= 0)
    ensures (result >= y)
{
    return x;
}
CPP

# Nor one under an implication's antecedent, which supposes it only where the
# antecedent holds.
refuse implication_callee \
    "verified function 'f' does not satisfy its contract" <<'CPP'
verified unsigned f(unsigned x, unsigned y)
    expects (y <= x ==> @N(x) - @N(y) >= 0)
    ensures (result >= y)
{
    return x;
}
CPP

# Nor one in a conditional's arm.
refuse conditional_callee \
    "verified function 'f' does not satisfy its contract" <<'CPP'
verified unsigned f(unsigned x, unsigned y)
    expects ((x < y ? true : @N(x) - @N(y) >= 0) && (y <= x ? @N(x) - @N(y) >= 0 : true))
    ensures (result >= y)
{
    return x;
}
CPP

# Nor one inside a quantifier in the operand `x < y ||` guards.
refuse quantified_callee \
    "verified function 'f' does not satisfy its contract" <<'CPP'
verified unsigned f(unsigned x, unsigned y)
    expects (x < y || forall (@N k) { @N(x) - @N(y) + k >= 0 })
    ensures (result >= y)
{
    return x;
}
CPP

# A quantifier that `||` reads first owes its subtraction whatever the other
# operand is, so the callee relies on it and each caller owes it.
refuse quantified_caller \
    "call-site precondition for 'g -> f' is not proven" <<'CPP'
verified unsigned f(unsigned x, unsigned y)
    expects (forall (@N k) { @N(x) - @N(y) + k >= 0 } || x < y)
    ensures (result >= y)
{
    return x;
}

verified unsigned g()
    ensures (result >= 5u)
{
    return f(1u, 5u);
}
CPP

# A postcondition owes its own subtraction, whatever disjunct follows, or a
# caller would learn `y <= x` from it.
refuse postcondition_owed \
    "verified function 'f' does not satisfy its contract" <<'CPP'
verified unsigned f(unsigned x, unsigned y)
    ensures (@N(x) - @N(y) >= 0 || true)
{
    return 0u;
}
CPP

# A loop invariant owes it on entry.
refuse invariant_owed \
    "loop invariant 'f loop at line 6 invariant 1' does not hold on entry" \
    "return path 'f path 1' does not satisfy its contract" <<'CPP'
verified unsigned f(unsigned x)
    expects (x < 10u)
    ensures (result >= 100u)
{
    unsigned i = 0u;
    while (i < x)
        invariant (@N(i) - @N(x) >= 0)
        decreases (x - i)
    {
        i = i + 1u;
    }
    return i;
}
CPP

# `old(x)` is the entry value: decrementing does not make the difference 1.
refuse entry_difference \
    "return path 'f path 1' does not satisfy its contract" <<'CPP'
verified unsigned f(unsigned& x)
    expects (x < 10u)
    ensures (@N(x) - @N(old(x)) == 1 && result == 0u)
{
    x = x - 1u;
    return 0u;
}
CPP

# SPEC: CXXTYPE-004, CXXTYPE-011, CXXTYPE-012, CONTRACTCOMP-003
# The true claims: the wrapped values stated exactly, truncating division and
# remainder, a negation short of the least value, a precondition whose owed
# subtraction the caller shows, preconditions an owed subtraction makes say
# `y <= x`, a divisor owed in a disjunct, and the entry value of a reference,
# each value printed as it runs and again by the erased program.
cat > "$run/accepted.cpp" <<'CPP'
#include <cstdio>

verified unsigned successor(unsigned x)
    ensures (@Z(result) == (@Z(x) + 1) % 4294967296)
{
    return x + 1u;
}

verified unsigned triple(unsigned x)
    expects (x < 1000u)
    ensures (@Z(result) == @Z(x) * 3)
{
    return x * 3u;
}

verified unsigned negate(unsigned x)
    expects (x > 0u)
    ensures (@Z(result) == 4294967296 - @Z(x))
{
    return -x;
}

verified int widen(signed char c)
    ensures (@Z(result) == @Z(c))
{
    return c;
}

verified int quotient(int x)
    expects (x == -7)
    ensures (@Z(result) == @Z(x) / 2 && result == -3)
{
    return x / 2;
}

verified int remainder(int x, int y)
    expects ((x == -7 && y == 2) || (x == 7 && y == -2))
    ensures (@Z(result) == @Z(x) % @Z(y))
{
    return x % y;
}

verified long long negate_wide(long long x)
    expects (x > -9223372036854775807 - 1)
    ensures (@Z(result) == -@Z(x))
{
    return -x;
}

verified unsigned difference(unsigned x, unsigned y)
    expects (@N(x) - @N(y) >= 0 || x < y)
    ensures (result >= y)
{
    return x;
}

// An antecedent or an arm that puts the subtraction where it is negative is
// false: these preconditions say `y <= x`, and the caller owes it.
verified unsigned implied(unsigned x, unsigned y)
    expects (x < y ==> @N(x) - @N(y) >= 0)
    ensures (result >= y)
{
    return x;
}

verified unsigned arm(unsigned x, unsigned y)
    expects ((x < y ? true : @N(x) - @N(y) >= 0) && (x < y ? @N(x) - @N(y) >= 0 : true))
    ensures (result >= y)
{
    return x;
}

verified unsigned quotient_or(unsigned x, unsigned y)
    expects (@Z(x) / @Z(y) >= 0 || y == 0u)
    ensures (result == x / y)
{
    return x / y;
}

verified unsigned increment(unsigned& x)
    expects (x < 10u)
    ensures (@N(x) - @N(old(x)) == 1 && result == 0u)
{
    x = x + 1u;
    return 0u;
}

verified unsigned probe()
    ensures (result == 7u)
{
    unsigned v = 4u;
    const unsigned r = increment(v);
    return quotient_or(15u, 2u) + r + v - 5u;
}

verified unsigned at_least()
    ensures (result >= 1u)
{
    return difference(5u, 1u);
}

int main() {
    std::printf("%u %u %u %d\n", successor(4294967295u), triple(999u), negate(1u), widen(static_cast<signed char>(-1)));
    std::printf("%d %d %d %lld %u %u\n", quotient(-7), remainder(-7, 2), remainder(7, -2),
                negate_wide(-9223372036854775807), probe(), at_least());
    return successor(4294967295u) == 0u && negate(1u) == 4294967295u && remainder(-7, 2) == -1 &&
                   remainder(7, -2) == 1 && probe() == 7u && at_least() >= 1u && implied(5u, 1u) == 5u &&
                   arm(5u, 1u) == 5u
               ? 0
               : 1;
}
CPP
expected=$(printf '%s\n' \
    '0 2997 4294967295 -1' \
    '-3 -1 1 9223372036854775807 7 5')
for standard in c++17 c++20; do
    log="$run/accepted.$standard.log"
    "$CPPL" "-std=$standard" --cppl-trust-report "--cppl-emit-projection=$run/accepted.$standard.runtime.cpp" \
        "$run/accepted.cpp" -o "$run/accepted.$standard" > "$log" 2>&1 ||
        fail "the true claims were refused in $standard" "$log"
    grep -Eq '^Function contracts proven: +14$' "$log" ||
        fail "the true claims were not all proven in $standard" "$log"
    grep -Eq '^Unresolved obligations: +0$' "$log" ||
        fail "the true claims left obligations unresolved in $standard" "$log"
    grep -Eq '^Contracts holding vacuously: 0$' "$log" || fail "a true claim held vacuously in $standard" "$log"
    [ "$("$run/accepted.$standard")" = "$expected" ] ||
        fail "the true claims did not print what they claim in $standard"
    "$CLANG" "-std=$standard" -x c++-cpp-output -pedantic-errors -Werror=unsequenced \
        "$run/accepted.$standard.runtime.cpp" -o "$run/accepted.$standard.erased" \
        > "$run/accepted.$standard.erased.log" 2>&1 ||
        fail "the erased program did not build in $standard" "$run/accepted.$standard.erased.log"
    [ "$("$run/accepted.$standard.erased")" = "$expected" ] ||
        fail "the erased program printed otherwise in $standard"
done

echo 'integers claimed past a wrap, a rounding or an owed natural are refused; true claims hold'
