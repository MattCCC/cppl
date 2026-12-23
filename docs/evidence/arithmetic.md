# Machine arithmetic

[Implementation status](../STATUS.md#machine-arithmetic-status)

## Machine integer semantics

Unsigned `+`, `-` and `*` are the ring of integers modulo `2^width`: every
commutative-ring identity is definitional, comparisons are normalized only as
the machine type allows, and order consequences (`i < n` gives `i + 1 <= n`)
are proven by a linear-arithmetic rule whose certificates the kernel checks
against a constraint system it states itself, wrapping included. When
definitional equality and premise rewriting do not close a goal, automation
tries linear arithmetic over the premises, then rewriting with premise
equalities and with equalities between variables that arithmetic establishes.
A contradictory path is proven from its contradiction. See `SPEC.md` 7.1.1, 7.5
and 29.2.

Signed `+`, `-`, `*` and unary `-`, `/` and `%`, and integral conversions are
verified with their exact C++ semantics (`SPEC.md` 29, RFC 0019). Each
operation C++ defines only under a condition owes it on every path that
evaluates the operation: the exact result is representable, the divisor is not
zero, the operands are not the least value and `-1`, a value converted to a
signed type fits it (in every C++ mode). The obligation supposes the path's
guards, the `?:`, `&&` and `||` outcomes that select the operation, and only
the postconditions of calls C++ sequences before it, never the operation's own
result; afterwards the path supposes what was proven. Promotions and the usual
arithmetic conversions are the ones Clang recorded, and each operation is
performed in the common type they select, so two `unsigned char` values add as
a signed `int`; explicit integral casts are the conversions they name.
`char8_t`, `char16_t` and `char32_t` are the unsigned integers C++ makes them,
at the width Clang gives them, and `wchar_t` has the width and signedness the
Clang driver reports for the target. A bit-field holds the values of its width
and promotes by it, as Clang records, and a store into one owes that the value
fits, signed or unsigned, since C++ leaves the value of one that does not to the
implementation (C++20 [expr.ass], [dcl.init]; DECLCOVER-011). A specification's
C++ condition holds only where its operations are
defined, and a `pure` function, a total definition, refuses them. A `verified
pure` function whose contract states preconditions is a definition guarded by
them (`SPEC.md` PURE-008): a contract clause, a law, a proof's proposition, a
refinement's predicate or a loop invariant applying it owes them at its
arguments, under the outcomes of the `?:` that select it, as part of what it
states, and nothing supposes them; a verified body calling it owes them as any
call's precondition, a ghost's initializer included, so a verified pure body
may apply one. A pure function that is not verified applying one, a measure
applying one and a proof instantiated at a term applying one are refused by
name, and so is a validation of a refinement whose predicate applies one
(`e2e_verified_pure_applications`, `negative_verified_pure_applications`).
A clause may also apply a verified pure function whose body the core does not
unfold, such as one running a loop, where its contract characterizes it
(`SPEC.md` SPECEXPR-006): the application is a value of which only the
normal-return contract is known, equal arguments give one value, and its
preconditions are owed where it is evaluated; any other application, and one
under a quantifier, is refused with the reason
(`e2e_characterized_applications`, `negative_characterized_applications`).
Quotient and remainder by a constant are exact in linear arithmetic.
For unknown divisors the linear constraints bound the remainder. The
automation uses checked integer lemmas to bound the quotient and reconstruct
the dividend. A product of unknowns is
related to its factors by lemmas the automation proves and the kernel checks
(`compiler/automation/src/nonlinear.cpp`): where what the path established --
a precondition, a guard, a refinement, an invariant -- bounds each factor by
constants, a product of two to four factors lies between the least and the
greatest products of the bounds, the four McCormick inequalities relate it to
its factors, a square of either sign is not negative, and a common factor that
is not negative keeps the order of the other two. A signed product is shown
representable where each operand's proven range lies in a type narrow enough
that the kernel decides the product fits from the types alone. A quotient
guard can also establish representability where neither type alone suffices.
Examples of widening include two values promoted from 8- or 16-bit types, except two
`unsigned short` values, or two `int` values each converted to `long long`
before they are multiplied (`fixtures/integration/ledger.cpp`,
`Ledger::line_amount`; `fixtures/nonlinear_arithmetic.cpp`). Shifts, bitwise
operators and conversions to or from `bool` are verified as the
machine-arithmetic section below states.

## Bitvector decisions

The built-in `bitvector-decision` strategy handles equalities and tests
over small words, narrowing conversions, and low and high fields of
unsigned words up to 64 bits. Its search budget allows eight independent
input bits in total and fewer than 4096 proposition nodes. It keeps
the computation width and signedness of every intermediate operation.
It proves each split and substitution and submits the whole tree to
the kernel. Running out of search or evidence budget yields no candidate
(EQ-009, EQ-010, `unit_arithmetic_test`, `e2e_bitvectors`,
`negative_bitvectors`). External solver integrations are tracked separately.

Explicit lifts into `@Z` and `@N` preserve the value of the machine
expression at the lift (ARITH-001, ARITH-003, CXXTYPE-007). The
`integer_domains` and `sequenced_calls` tests distinguish lifting a
wrapped unsigned sum from adding one to the lifted maximum. They also
reject an implicit change of domain and a false equality at wraparound.

Fixed-width integer semantics are `IMPLEMENTED` for the modeled widths
from 1 to 64 bits. Arithmetic, shifts, bitwise operations, conversions
and comparisons use the promoted types Clang selects. An operation that
C++ defines only under a condition owes that condition on each path where
it is evaluated (RFC 0019, ARITH-001 to ARITH-017).

## Diagnostics and comparisons

A refused signed operation reports its promoted type and required numeric
range. Division and remainder name the quotient limit. Narrowing and
bit-field stores report the range at the destination. For a signed left
shift the representability note follows the selected language mode.
Coverage includes 8–64 bit destinations, a promoted unsigned short product,
one-bit fields and the C++17/C++20 shift boundary (`negative_signed_arithmetic`,
`negative_bit_fields`, `negative_enum_casts`, `negative_bit_operations`,
ARITH-005 through ARITH-008). A counterexample, when available, accompanies
the failed condition.

Unsigned addition, subtraction and multiplication use the ring modulo
`2^width` of the promoted common type (ARITH-003, EQ-002, EQ-009). Proofs
cover carry and borrow tests and cancellation under a common offset. For
an odd literal factor, automation can multiply both sides of an equality
by its modular inverse. The kernel checks the congruence and normalizes
the products at the original width. Even factors can map distinct inputs
to the same value. Tests reject cancellation in that case, replay with
a different coefficient and order claims that ignore a possible wrap
(`unit_arithmetic_test`, `e2e_linear_equalities`, `negative_linear_equalities`,
`e2e_arithmetic_properties`).

The six built-in integer comparisons use the promoted types Clang
selects, both as propositions and as Boolean results (EXPR-012,
EXPR-013). Linear order proofs account for possible wraps (EQ-009).
When an unsigned coefficient is even, scaling by the inverse of its odd
part leaves a power of two in the equation. For example, from
`2000006u * x == 2000006u * y` at 32 bits the search derives equality
modulo `2^31`. With both operands below `2^31` and `y < end`, it proves
`x + 1 <= end`. Admitting `x == 2^31` defeats the implication at `y == 0`,
`end == 1`. Tests check this boundary, proof replay with a weaker premise
and comparisons over all 65,536 pairs of signed and unsigned bytes
(`unit_arithmetic_test`, `e2e_linear_equalities`, `negative_linear_equalities`).

## Division and signed arithmetic

Division and remainder implement truncation toward zero at the promoted
type. Both owe a nonzero divisor and both exclude the signed minimum over
`-1` on every evaluating path (ARITH-007, ARITH-009). When a quotient is
itself a divisor the search can split on its being zero. In that case the
checked identity `x = (x / d) * d + x % d` gives `x = x % d`. For positive
`d` this contradicts `x >= d` or `x <= -d`. An input one short still fails
the divisor check. The kernel checks both branches and the original division
still owes its own conditions (`unit_arithmetic_test`, `e2e_unsigned_quotients`,
`negative_unsigned_quotients`, `e2e_arithmetic_properties`). The search is
bounded and does not decide arbitrary inequalities over symbolic divisors.
Signed overflow is checked at the promoted type before use of each
result (ARITH-006, DEFINEDBEHAVIOR-001). The arithmetic search proves
representability from linear constraints, checked bounds on both factors
or a guard through a quotient. For positive `b`, a proof of
`0 <= a <= MAX / b` also gives `0 <= a * b`, and `MIN / b <= a <= 0`
gives `a * b <= 0`. The search partitions `b` at powers of two. In each
interval it bounds either the product directly or the distance from the
quotient using the checked reconstruction identity. A strict sign needs
the corresponding strict bound on `a`. Tests exercise both factor orders,
the signed minimum, zero, a guard one short and an attempted replay under
a weaker guard (`unit_nonlinear_arithmetic_test`, `e2e_signed_arithmetic`,
`negative_signed_arithmetic`, `e2e_quotient_bounds`, `negative_quotient_bounds`).
If the search cannot prove representability, verification fails.

Signed addition, subtraction and negation use the exact linear result
under their representability obligations. For products, the sign cases
also apply when the product occurs in a comparison. The full range
`[-46340, 46340]` of each of two factors gives the bounds
`[-2147395600, 2147395600]` on their signed 32-bit product even though
translating the whole first interval to start at zero would make a
corner overflow. The tests cover the corresponding 64-bit bounds and
reject each stronger claim at a reachable corner (ARITH-006,
`unit_nonlinear_arithmetic_test`, `e2e_nonlinear_arithmetic`,
`negative_nonlinear_arithmetic`). Proof search remains bounded.

## Conversions and updates

Integral conversions use the types Clang resolved (ARITH-008).
An unsigned target receives the residue. A signed target requires a
proof that the value fits, including in C++20 and C++23. For example,
given unsigned operands, `stride > 0` and `count <= INT_MAX / stride`,
the checker can establish that `count * stride` fits in `int`. On each
divisor interval the search compares the product with the quotient
times the divisor, then reconstructs the original bound. Tests cover
explicit casts, initialization, assignment and return, round trips
and a guard allowing one value too many for each of four signed widths
(`unit_definedness_arithmetic_test`, `unit_nonlinear_arithmetic_test`,
`e2e_unsigned_quotients`, `negative_unsigned_quotients`,
`e2e_signed_arithmetic`, `negative_signed_arithmetic`).

A compound assignment, `++` and `--` of any modeled integer type, `bool`, every character
type, an enumeration whose promotion Clang gives and a narrow bit-field included,
computes where C++ does (ARITH-013): at the type the operands convert to, a right
operand wider than the target among them, or at the target's promoted type for a shift,
`++` and `--`, at the width of `int` the Clang driver reports. The result is converted
back, each operation and the conversion owing its condition, through a pointer or an
element as through a name (`e2e_bit_operations`, `e2e_bool_integers`,
`e2e_compound_integer_types`, `e2e_pointer_updates`, `negative_compound_integer_types`,
`negative_pointer_updates`, `negative_bit_operations_adversarial`). The kernel
checks `|=`, `&=` and `^=` on two unconstrained `bool` values by cases on
their promoted values (`e2e_bit_bounds`, `negative_bit_bounds`).

A caller can reserve room for an increment after a verified multiplication
through a reference. For example, `count <= 32766u / stride` with positive
`stride` suffices for a callee requiring `count <= 32767u / stride`. The
caller then uses the product in the proven postcondition to justify the
next conversion to `short`. Tests reject the reversed comparison and the
increment when the first update can already reach 32767
(`e2e_compound_integer_types`, `negative_compound_integer_types`).

## Bit-fields and bit operations

A bit-field promotes by its width as Clang records
(`negative_signed_arithmetic`). An integer cast to an enumeration whose
underlying type is fixed, scoped or written `: T`, is the integral conversion to
that type, owing that a signed one holds the value (`e2e_enum_casts`,
`negative_enum_casts`). `char8_t`, `char16_t` and `char32_t` are the unsigned
integers C++ makes them, at the width Clang gives them; `wchar_t` has the width
and signedness the Clang driver reports for the target (`__WCHAR_WIDTH__`,
`__WCHAR_UNSIGNED__`), and is modeled only where the analysis gives it that
width and a parse is given that answer. Each promotes and converts as Clang
records it
(`e2e_character_types`, `negative_character_types`). Shifts and
bitwise operators are `IMPLEMENTED`. The operators `<<`, `>>`, `&`, `|`,
`^`, `~` and the compound assignments
`<<=`, `>>=`, `&=`, `|=`, `^=` are lowered exactly onto the existing ring,
quotient and remainder primitives (`compiler/obligations/src/bits.cpp`): a shift
is the product with, or truncating quotient by, `2^count` (a selection over the
counts where the count is not a constant), a constant mask is a sum of remainder
runs, and two unknown operands are decomposed bit by bit. Every shift owes a
count in `0..width-1` (DEFINEDBEHAVIOR-004). The language mode is the one the
Clang driver compiles in, asked of it with the program's own arguments (its
`__cplusplus` and `__STRICT_ANSI__` under `-E -dM`), whatever selects it: an
option, a configuration file or the driver's default. The analysis is given it
explicitly as `-std=`, a verification interface records it and is refused in
another mode, and a unit whose mode cannot be established, or whose arguments
define `__cplusplus` anew, is not verified (ARITH-014). Before C++20 a signed
shift owes a nonnegative operand and, shifting left, a result its type holds
(DEFINEDBEHAVIOR-005); from C++20 it owes its count alone, `<<` is the product
reduced modulo `2^w` and `>>` the quotient rounded down
(`e2e_shift_modes`, `e2e_bit_operations`, `negative_bit_operations`). An
elaboration given no mode, which the driver never does, owes the conditions of
every mode, which asks more and never less. Conversions to a signed type
owe that the value fits in every mode, as ARITH-008 says. This moved the
verification semantics to `cppl-verification-10`. Because an operand is restated up to once
per bit, or a count once per selection, each nested operation multiplies the
term by the width. The shift and bitwise operations of one value are bounded
to `kMaxBitTermNodes` (2^16) nodes, and one past the bound is refused as
unsupported semantics before its term is built. Four 64-bit operands of `&` once
exhausted memory and are now refused (`negative_bit_term_bound`). So are some
laws that verified slowly before, such as `Eq(x ^ y ^ z, x ^ y ^ z)` at 64
bits. A local does not shorten the term, since its value is substituted where
it is read. A claim about a shift by a non-constant count is proven by
splitting on the count, from the root of the selection the core states, once
per condition, under a budget of its own (`kMaxCountSplits`, 128), each case
the path's premises exclude closing by their refutation: `x >> k <= x` for
`k < 64`, `x >> k <= x / 2` where `k >= 1`, `x << k >= x` where `x < 2`.
`x & y`, `x | y` and `x ^ y` of two unknowns are related to their operands by
one lemma for each unsigned type, which the automation builds and the kernel
checks (`compiler/automation/src/bit_bounds.cpp`): `x & y` is at most each
operand, `x | y` at least each and, where `x + y` does not wrap, at most it,
and `x ^ y` at most `x | y`, for signed operands the path shows not negative
too and for the compound assignments; a claim one step past these is refused
with its counterexample (`e2e_bit_bounds`, `negative_bit_bounds`,
`unit_bit_bounds_test`). This changes what verifies, also under
`cppl-verification-12`. The search can now use a power-of-two bound
for both operands of OR and XOR. It can prove `(x | y) <= 255` for two
unsigned bytes and `(x & y & z) <= x` for unsigned operands
(`bit_ranges.cpp` and its refused twin). At a leaf of a count selection,
the search can establish another count by linear arithmetic and substitute
it in a goal or a premise. This covers consecutive counts, counts adding up
to 63 and a C++17 signed left shift guarded by a shifted upper bound.
The kernel checks the equality and the substitution. A weaker sum bound
and a count that may reach 64 are refused (`e2e_bit_bounds`,
`negative_bit_bounds`, `unit_bit_bounds_test`). Independent counts may
still exhaust the case budget. The compiler refuses operations past
`kMaxBitTermNodes`. Every goal that
uses the lemma carries its evidence, about 3 MB as `--cppl-emit-evidence`
writes it for 32-bit operands and 6.5 MB for 64-bit ones, which the compiler
holds while it checks the translation unit. The lowering's identities are proven
over the model's integers in `formal/rocq/Bits.v`, as correspondence lemmas
outside the trusted base. The arithmetic property test runs every operator at
the edges of eight types and seeded values, in C++17 and C++20, against the
host's executed value and the standard's definedness for the mode
(`e2e_arithmetic_properties`). Before C++20 a signed `>>` of a negative value,
and a signed `<<` whose product only the unsigned type holds, are defined with a
value the implementation chooses. Both are refused, by the nonnegative operand
and the representable result a signed shift owes before C++20, as a conversion
to a signed type owes that it keeps its value in every mode (ARITH-008). A conversion between `bool` and an integer
type, implicit or written, is what C++ defines it to be: an integer converts
to `bool` as whether it is nonzero, and `bool` to an integer as 1 when true and
0 when false (`negative_boolean_conversions`). An enumeration whose underlying
type is fixed is a value of that type. An unscoped one without a fixed type
holds the values of the narrowest integer type that holds its enumerators,
signed where one is negative ([dcl.enum]/8): `enum Phase { idle, busy, done }`
holds 0 to 3 and `enum Balance { owed = -1, even, ahead }` holds -2 to 1, and
it is modeled as that type. A value of an unscoped enumeration converts to an
integer type as that value and to `bool` as whether it is nonzero, a bit-field
of one at least as wide as its values holds each of them, and a cast of any
enumeration's value to an integer type is that value converted. An integer
cast to an unscoped enumeration without a fixed type owes that its value is one
of the enumeration's, whatever the signedness, since C++ leaves any other
undefined ([expr.static.cast]/10; `Definedness::Enumeration`). libclang does
not say whether a type is fixed; the bridge reads it from the declaration Clang
prints, ` : T` after the name exactly where it is (`fixed_underlying_type` in
`clang/src/enumerations.cpp`), and a cast to an enumeration whose printed
declaration has any other shape, such as one with an attribute, is refused by
name, as is a cast to one whose enumerators are all 0, which C++17 gives the
value 0 alone. Such an enumeration's value is read as its whole underlying
type, which asks more and never less (`e2e_unscoped_enumerations`,
`negative_unscoped_enumerations`). This changes what verifies, also under
`cppl-verification-12`.
A non-volatile integer constant of static storage can use arithmetic
in its initializer. Each read owes that evaluation is defined unless
the language has already required a constant expression. A floating
constant needs `constexpr`. A fold alone cannot justify an overflowing
initializer or an undefined index (`negative_global_constants`,
`e2e_constant_indices`, `e2e_memory_safety_profile`).

`<cppl/wrapping.hpp>` supplies `cppl::Wrapping<T>::add`, `sub` and `mul`.
Each pure definition reduces into the specified signed or unsigned integer
type, including narrow integers and plain `char` (ARITH-015 to ARITH-017).
Only instantiated members contribute definitions (TEMPLATE-001, PURE-005).
`e2e_wrapping` checks symbolic cancellation, signed wrap and the erased
program against wider arithmetic. `negative_wrapping` refuses an ordinary
signed sum without a range proof and rejects unsupported types.

`<cppl/checked.hpp>` supplies `cppl::Checked<T>::add`, `sub` and `mul`.
Each verified call returns the overflow flag and writes the residue to a
`T&` even on overflow. Both results have contracts in terms of pure
overloads. The arithmetic search can unfold the flag in a caller's
premise and prove both cases with the existing kernel rules
(`e2e_checked`, `negative_checked`, `unit_arithmetic_test`).

`<cppl/saturating.hpp>` supplies `cppl::Saturating<T>::add`, `sub` and
`mul`. The pure definitions choose the endpoint from the operands on
overflow, including unsigned subtraction below zero and the signed minimum
times minus one. `e2e_saturating` proves bounds and checks every byte pair
and wider boundaries before and after erasure. `negative_saturating` checks
false endpoints and unsupported types. All three headers install under
`include/cppl` and use the existing builtin correspondence (TCB-EFFECT-008).

## Checked arithmetic and comparisons

Checked arithmetic builtins are `IMPLEMENTED` (RFC 0034, ARITH-015 to
ARITH-017, `TRUST.md` TCB-EFFECT-008). The bridge checks Clang's declaration
before modeling a call. `__builtin_add_overflow(a, b, &x)`,
`__builtin_sub_overflow` and `__builtin_mul_overflow` store the core's wrapping
operation at the type of `x` and return the negation of its representability
test, where `x` is a local or a parameter of a standard integer type, a
reference parameter's referent included, whose type holds every value of each
operand's type. The call is a write of `x` after its operands, admitted where
C++ evaluates it with the full-expression -- returned, negated, in an
initializer, as a statement -- and as an operand of an `if` condition's `&&` or
`||`, which is lowered on the route that evaluates it; a loop carries the write
as it carries an assignment. Proof search splits cases on a representability
test as on a comparison. When a contract uses the flag as a value, a linear
step, product bounds or a quotient guard can establish that bit before
substitution. The kernel checks the evidence, including each bound.
`e2e_overflow_builtins` compares both outputs against exact integer arithmetic
for every pair of signed bytes and every pair of unsigned bytes for all three
operations, before and after erasure, in C++17, C++20 and C++23. A contract
reading the stored value where the flag is
false is proven, and one reading it where the flag may be true is refused with
its counterexample (`e2e_overflow_builtins`, `negative_overflow_builtins`).
Refused by name: the builtin in an arm of `?:` or on some paths of `&&` or `||`
outside an `if` condition, writing a global, a member, through a pointer, a
`volatile`, `static` or `bool` object, an operand wider than the object, a read
C++ does not order against the write, the typed variants such as
`__builtin_saddl_overflow`, and any other address-of (CONSTRUCT-022).

A call `__builtin_expect(e, c)` is the value of `e` where `c` is an integer
constant expression (ARITH-019). Clang decides that where the call stands: a
literal is one, and any other `c` is put to it as a template argument in a
second parse of the unit. Refused, for the reason the message names, are a `c`
whose evaluation is undefined, writes or reads what is no constant; one that
may do something else in the call than in a constant expression, because it asks
where it is evaluated, allocates, makes an object of class type, computes in
floating point, writes in an order C++ leaves open, or calls what the unit does
not show; and a function of the program that overloads the name. A `constexpr`
variable that holds the value is accepted for each of the second kind
(`e2e_builtin_expect`, `negative_builtin_expect`, `unit_expectations_test`).

A three-way comparison (CONSTRUCT-044, `TRUST.md` TCB-ARITH-006) of integers,
`bool` values, enumerations or modeled floating values, whose result is tested against literal 0 where it
stands -- by `<`, `<=`, `>`, `>=`, `==` or `!=`, with the 0 on either side, or
by `std::is_lt`, `std::is_lteq`, `std::is_gt`, `std::is_gteq`, `std::is_eq` or
`std::is_neq` -- is the same relation between its operands as Clang converted
them, the 0 on the left swapping the operands; it owes nothing more, since the
comparison is defined for every value. Two floating values of which one is a NaN are
unordered: of the tests only `!= 0` holds (`e2e_floating_forms`). Refused by name: an ordering
stored, passed or returned, or produced by a class's `operator<=>`, defaulted
or not; two orderings compared with each other, or one with anything but
literal 0; and `<=>` of pointers or of floating values where floating point is not modeled
(`e2e_three_way`, `negative_three_way`).

## Floating point

Binary32 and binary64 arithmetic implement the model of RFC 0030
(FLOAT-001 to FLOAT-004, COVERAGE-012, CONSTRUCT-002,
`TRUST.md` TCB-ARITH-007 to TCB-ARITH-010).
`float` and `double` are the kernel's binary32 and binary64 where the driver
establishes, for the options and pragmas a unit is compiled with, IEC 559
formats evaluated without excess precision or contraction: the target's
macros, `__FLT_EVAL_METHOD__` 0, SSE registers on x86, contraction turned off
by name (`-ffp-contract=off` or `-ffp-model=strict`, since Clang contracts by
default in C++), no fast-math option, configuration file or floating-point
pragma. Otherwise every floating type is refused, naming what was not
established, and `long double` and the other floating types always are. A
literal is read from its encoding alone, a `float` one only where binary32
holds it exactly. `+`, `-`, `*`, `/`, unary `-`, the six comparisons,
conversions between the formats and to and from integer types, and updates of
a local, member or element are lowered onto the float primitives, and each
operation owes what C++ leaves undefined of it where it is evaluated: a
divisor other than +0 and -0, a result that is an infinity or a NaN only where
an operand is one, and a truncation the integer type holds. On literals the
kernel's evaluation decides it. On unknown values it is proven where literal
bounds in scope make the operation defined: each operand's bounds bound the
operation's value through the rows of `cppl-core-0.13.0` (the monotonicity of
each operation in each operand, orders chained, finiteness between finite
bounds), a product of factors of either sign is taken by cases on one's sign,
and the kernel checks every step (`compiler/automation/src/float_bounds.cpp`).
Where the bounds admit an overflow, a NaN, a zero divisor or a truncation the
type does not hold, it stays unproven: a quotient by a divisor bounded below
only by +0, which may be subnormal, among them. Integer bounds carry
through rounding by monotonicity. For conversions between formats, search
can use stated bounds on the converted value. A sum or difference of unbounded unknowns stays
unproven even where it is defined. `-x` is defined of every `x`. A comparison of
unknowns is decided by following the orders in scope from one value to the other,
however many lie between. One that holds excludes the one that reverses it, so a path
whose conditions contradict each other returns nothing that must be proven.
Formal `Eq<T>` for a floating type states identity of modeled values.
It distinguishes signed zeros and is reflexive even on the modeled NaN.
The C++ test `x == y` instead compares zeros equal and is false for NaN.
A successful equality gives both weak orders. An order that holds excludes
NaN for both operands. A failed order gives the reverse comparison only
with independent evidence that neither operand is NaN. The search applies
this to clamps, chains of equalities and disjunctions that handle NaN
(`e2e_floating_orders`, `negative_floating_orders`, `e2e_floating_comparisons`,
`negative_floating_comparisons`). The default floating-point
environment is reported beside each claim that rests on it, never as a kernel
fact, and travels through calls and verification interfaces
(`e2e_floating_values`, `negative_floating_values`, `e2e_safety_subset`, the
`float-bridge-*` mutation entries).

A floating value may be stored in a scalar object. A member left out of an
initializer is +0, one with a literal as its default value holds it, and
verified constructors, braced initializers, `thread_local` variables, lambda captures
and parameters, ghosts, range-based `for`, the
elements of `std::vector`, `std::span` and `std::array` and the payloads of
`std::optional`, `std::variant` and `std::expected` take one. A verified handler
can catch a floating value by type but cannot read its parameter
(EXCEPTCONCUR-008). A named constant, at
namespace scope or `static`, is the value Clang computes for it where it is declared
`constexpr` or initialized by a literal; one whose initializer overflows, is
invalid or writes a literal outside its type's range is refused. An update is
computed in the type C++ computes it in and converted back, as in `f += 0.1` of a
`float` and `n *= 1.5` of an `int`, and owes that the result fits. A
floating value converts to `bool` as `x != 0`, which is true of a NaN
(`e2e_floating_forms`, `negative_floating_forms`). Branches may return different
floating values. `?:` can select an initializer of a local or a ghost, the
value in an assignment or update, a call argument, a return value or an
operand of a floating operation or comparison. Each arm owes only its own
operations. Ghosts bind the selected value before the next declarator and
erase in full. An effect in either arm prevents erasure
(`e2e_floating_selections`, `negative_floating_selections`). The bridge
refuses unsupported selection sites and operations reading more than 64
arms. The library models cover selected numeric functions separately.
Calls such as `std::sqrt`, `std::fma` and floating environment access
remain outside RFC 0030.
