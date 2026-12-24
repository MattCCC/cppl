# RFC 0064 — Quotient types in typed Law units

## Status and scope

Implemented in part for C++L 1.2.0 as SCHEMA-086 to SCHEMA-088 and
SCHEMA-096, with these differences from the design below. The reader finds the
equivalence and independence claims by comparing each opened statement with the
prefix claims, and the declaration states them as Laws of the unit, so a claim
that is not proven fails the unit. An earlier Law with the same statement
proves such a claim and may have a written proof (see "Claims by written
proof"). `pair(a, b)` is non-dependent: both components have ordinary types.
Quotients are closed (no static parameters), lifts bind values only, and a
quotient type inside a function type or a collection is refused. A quantifier
in the statement of a Law binds a value of a quotient whose carrier is an
ordinary value type; it binds no pair, subtype or function (SCHEMA-031), and so
no value of a quotient over one of them. A definition
may return a dependent pair. The Rocq counterparts of QR2 to QR6 and of the
pair rules are in `TypedLawReplay.v`, so the reference checker decides a Law
over quotients again. It decides where a value of a quotient may stand (QR5)
also in a Law whose other nodes it leaves to the reader, such as one with a
`match` or a `lambda`. The library header `<cppl/rational.hpp>` defines the
rational numbers as the quotient `Rational` (see "Rationals"). It is a library
type and no domain: `@Q` and `@R` stay refused, because the set of `@` domain
constructors is closed (CXXTYPE-005).

The original proposal follows. The scalar quotient of SCHEMA-012
(one unrestricted scalar carrier, a quantifier-free relation, scalar lifts)
stays as it is and is not extended. This RFC gives typed Law units one
general quotient mechanism over which the mathematical library defines `@Q`
and, once the extension in "Reals" exists, `@R`. Nothing under `kernel/`
changes. No axiom, no choice principle and no trusted Law is added. Until the
reader rules below are implemented, `@Q` and `@R` stay refused by name
(CXXTYPE-005).

## Motivation

A rational number is a class of integer pairs; a real number is a class of
Cauchy sequences of rationals. Both need a quotient whose carrier is not a
scalar and whose relation may be quantified (the relation of the reals is a
Pi-1 statement). The scalar certificate cannot state either: it admits one
scalar carrier and quantifier-free relations. Typed Law units already check
dependent pairs, subtypes, functions, quantified propositions, definitions
and written proofs (SCHEMA-070). A quotient there costs one type former, one
declaration form and one translation in the reader.

## Design: the setoid reading

A quotient `Q` over a carrier `C` with relation `R` is read as `C` itself,
with equality at `Q` read as `R`. Every operation that takes a value of `Q`
must respect `R`; the reader admits only such operations, and every one of
them carries a checked proof of that respect. A Law over `Q` is then proven
for every representative, which is at least as strong as the Law over the
classes, and every proposition the language can state about values of `Q` is
invariant under replacing a representative by a related one. No class is
ever chosen a representative: every value of `Q` in a term is given by a
term over carriers.

### Source

```cpp
@quotient Frac(@Sigma(@Z n){@N} x, @Sigma(@Z n){@N} y) =
    fst(x) * @Z(snd(y) + @N(1)) == fst(y) * @Z(snd(x) + @N(1));
@lift plus(Frac a, Frac b) : Frac =
    pair(fst(a) * @Z(snd(b) + @N(1)) + fst(b) * @Z(snd(a) + @N(1)),
         snd(a) * snd(b) + snd(a) + snd(b));
law reflexive(Frac a) proves(a == a);
```

The grammar of `@quotient` and `@lift` (GRAMMAR 3.1) is unchanged; a lift
may already list several parameters. One expression form is new: the pair
constructor `pair(a, b)` (see "Grammar").

### Certificate nodes

The typed `definitions` block (`compiler/artifact/src/evidence_definitions.cpp`)
gains one declaration form beside `definition`:

```text
(quotient name_Q (context S...) C R)
```

`S...` are static binders as for a definition (`sort`, `level`, `prop`,
`family`, `dict`), `C` is the carrier, checked under `S...`, and `R` is a
proposition checked under `S...` followed by two binders of type `C` (slots
`n` and `n+1` for `n` static binders).

A type refers to a declaration by its position in the block, where
definitions and lifts count too, and instantiates its static binders:

```text
(quot k A...)
```

A lift is an ordinary `(definition name_f (context ...) U F)` whose context
contains one or more binders of a `quot` type. In `F` such a binder has the
carrier type of its quotient: the body sees the representative. So does a term
of evidence, which the reader takes over the carriers (SCHEMA-077). The
compiler encodes both that way: `concat(a, b)`, a literal `{}` in the place of
`a` and `@Z(a)` are typed at the carrier. In a statement and in `R` the
compiler keeps the quotient type of a value, and QR5 holds.

### Reader rules

- QR1. A `quotient` declaration is well formed when its context is, `C` is an
  ordinary value type, a `subtype`, a `sigma` or an `fn` under it, and `R` is
  a proposition under the context and two binders of type `C`.
- QR2. The declaration is usable only after three typed Law claims in the
  prefix whose statements are exactly, over the static binders and fresh
  carrier binders, `R(x,x)`, `R(x,y) ==> R(y,x)` and
  `R(x,y) && R(y,z) ==> R(x,z)`. The reader rebuilds each statement from the
  declaration and compares it byte for byte, as `quotient()` does for the
  scalar group. They are ordinary typed Laws: automation or an earlier Law
  with a written proof (SCHEMA-070, SCHEMA-096) proves them.
- QR3. `(quot k A...)` is well formed when `k` names a usable declaration
  and `A...` match its static binders. It is admitted as the type of a direct
  Law parameter, of a lift parameter and of a definition or lift result, as
  the result of a function signature, and as the type of a variable quantified
  in a Law's statement when its carrier may be quantified (SCHEMA-031). It is
  refused by name everywhere else: collection elements, map keys and values,
  subtype carriers, pair components, family results, dictionary fields and the
  domain of a function signature. A function from a quotient would owe a
  respect Law at every instantiation; that is a later extension, not an
  implicit premise.
- QR4. A lift `f` with quotient parameters `j1 < ... < jm` is usable only
  after one independence claim per quotient parameter `j`, in that order.
  Its statement binds the lift's context and one more carrier binder `x'`
  after it, assumes `R_j(x_j, x')` and concludes
  `f(..., x_j, ...) ≈ f(..., x', ...)`, where `≈` is equality at `U`, or the
  relation of `U` when `U` is itself a quotient. Changing the arguments one
  at a time and chaining with the transitivity of `≈` gives independence in
  all arguments together.
- QR5. A value of a quotient type is observed only by a lift, by equality
  at its type, by passing it to a Law or lift parameter of that type, and as
  an arm of a choice or branch whose guard does not observe it. `value`,
  `fst`, `snd`, `size`, `at`, `heq`, `decide` of an equality at a quotient
  and a quotient value as a choice guard operand are refused by name. So are
  a call of such a value, a collection constructed from one, a `match` on one
  or with one as an arm, and a function whose body is one. The type of a
  binder names no value of a quotient, not even in a lift or an equality:
  types are compared as they are written, so equal values of the quotient
  would give different types.
- QR6. Opening. After the Law is typed, and before reduction, the reader
  rewrites it: each `quot` binder takes its carrier; each `eq` whose operands
  infer a `quot` type becomes `R` instantiated at the static arguments and
  the two operands; each lift application unfolds through
  `apply_definition` as any definition does. The opened Law then goes
  through the existing reduction, automation, kernel proof and replay.

### Soundness

Interpret `(quot k A)` as the classes of `C[A]` under `R[A]`, which QR2
proves to be an equivalence. By QR4 every lift maps related representatives
to equal (or related) results. By QR3 and QR5 nothing else observes a
representative: equality is `R`, which respects `R` by symmetry and
transitivity, and Laws and lifts quantify over every representative. By
induction on terms and propositions, every proposition of the language is
invariant under replacing a representative by a related one. A Law the
opened reading proves for all representatives therefore holds for all
classes. The opening adds no premise and no fact; it only reads equality at
`Q` as `R`, which is its definition.

### Erasure, interfaces and replay

Quotients are mathematical: nothing reaches VIR or the erased program. An
interface (TU-004) restates the declaration and the claims of QR2 and QR4;
an importer replays them. `cppl-recheck` rebuilds the expected statements
of QR2 and QR4 itself. The formal model of the typed reader
(`TypedLawReplay.v`) needs the opening of QR6 and the checks of QR2 to QR5;
that is a change of the formal reader, not of the kernel.

### Claims by written proof

The automation proves a relation such as
`fst(x) + snd(y) == fst(y) + snd(x)` transitive, because the equations are
linear. It does not prove this for fractions: from `a * e == c * d` and
`c * f == b * e` the equation `a * f == b * d` follows only by cancelling the
denominator `e`, which is never zero. Such a claim needs a written proof.
SCHEMA-096 takes it from an ordinary Law over the carrier that stands before
the declaration:

```cpp
@def cross(@Sigma(@Z n){@N} x, @Sigma(@Z n){@N} y) : @Prop =
    fst(x) * toInt(snd(y) + @N(1)) == fst(y) * toInt(snd(x) + @N(1));
law crossTransitive(@Sigma(@Z n){@N} x, @Sigma(@Z n){@N} y, @Sigma(@Z n){@N} z)
    expects (g : cross(x, y), h : cross(y, z))
    proves (cross(x, z))
{
    let s : @Z(0) < toInt(snd(y) + @N(1)) = {}
    let t = chained(fst(x), fst(z), fst(y), toInt(snd(x) + @N(1)), toInt(snd(y) + @N(1)), toInt(snd(z) + @N(1)));
    exact cancel(fst(x) * toInt(snd(z) + @N(1)), fst(z) * toInt(snd(x) + @N(1)), toInt(snd(y) + @N(1)));
}
@quotient Fraction(@Sigma(@Z n){@N} x, @Sigma(@Z n){@N} y) = cross(x, y);
```

`chained` and `cancel` are two Laws over integers;
`tests/fixtures/typed_quotient_rational.cpp` has the whole unit, with addition
and strict order as lifts. Three decisions lie behind the rule:

- No new syntax. A proof body at `@quotient` or `@lift` would hold up to three
  proofs, or one for each quotient parameter, and each would need a name for
  its variables and premises. A Law has all of that, and other Laws may use it.
- The declaration keeps its claims. `FractionTransitive` still exists, in the
  form that the reader rebuilds from the declaration, and its proof is the cut
  over `crossTransitive` alone. The reference checker compares the statement of
  a claim without unfolding a definition, so it would not recognize a Law that
  calls `cross`. The cut has both statements unfolded by the reader. No reader
  and no trust entry changes.
- The Law is over the carrier. Before the declaration the quotient does not
  exist, and a Law over its values could not name their representatives (QR5).
  The claim of the first parameter of `plus` is therefore a Law with the
  premise `cross(x, z)` and the conclusion `cross(sum(x, y), sum(z, y))`, where
  `sum` is the body of `plus` as a definition over pairs. It binds `x` and `y`
  as `plus` does, and then `z`.

The compiler finds the Law by its statement and not by a name. A Law that
misses the statement by an order of premises or by a further premise proves
nothing here. The claim is then proven by the automation or refused, and the
refusal describes the Law that would prove it. The names of the claims are
taken (SCHEMA-040): no other declaration of the unit at file scope may have
one.

### Bindings without a proposition

`let r = LengthSymmetric(a, b);` states what the claim concludes at `a` and
`b` (SCHEMA-077): `size(b) == size(a)`, a proposition over representatives
that no statement over the quotient may contain (QR5). Such a claim of a body
is stated over the carriers as a whole, its context, its other premises and
its goal opened by QR6. A lemma is compared with the opened sequent anyway
(SCHEMA-072), so the claim that uses it does not change, and the claim of the
Law keeps its quotients: a Law that one such claim proves is the cut over it.

The compiler has the reader open the sequent, with the computed propositions
in their places: a proposition written beside a binding may name it as the
bound of a read. Those places are an argument of `expanded_schema`, the
function by which a writer reads a statement back, and no part of a
certificate, so the reader accepts no further one. The compiler does not
replace the computed proposition by a written one. `size(b) == size(a)` has
none, and `b == a` is what the reader opens, not what it computed.

## Grammar

- `pair(a, b)`: the dependent pair constructor, the inverse of `fst` and
  `snd`. It is checked against an expected `@Sigma(A x){B}`: `a` against `A`
  and `b` against `B` with `x` replaced by `a`. The expected type is the
  declared result of a definition or lift, or the parameter type of the
  argument position. Without one it is refused by name.

## Rationals

`<cppl/rational.hpp>` defines `Rational`, the quotient called `Frac` above: a
numerator of `@Z` and a denominator `d + 1` for `d` of `@N`, so every
representative has a positive denominator by construction and no subtype is
needed in a pair component. Equality is cross multiplication.
`rational_fraction(n, d)` is `n / (d + 1)`, and `rational(n)` embeds an integer
as `(n, 0)`. `rational_sum`, `rational_product`, `rational_negative` and
`rational_less` are lifts with their independence Laws; the automation proves
cancellation by a positive factor and positivity of products one step at a
time, so transitivity and the independence Laws have written proofs
(SCHEMA-070, SCHEMA-096).

The Laws `rational_...` state an ordered field that is dense and Archimedean.
Division has no operation. The quotient of `a / p` by `b / q` has the
denominator `p * b`, whose predecessor would have to be written as a term of
`@N`, and a typed Law has no term that turns an integer into a natural. The
quotient is therefore stated by two Laws: `rational_division_exists`, for every
divisor other than zero, and `rational_product_cancel`, that it is the only one.
A quantifier binds no pair (SCHEMA-031), so a Law that states the existence of
a rational binds a numerator and a denominator. `rational_as_fraction` states
that every rational has this form.

A Law over pairs can be cited at values of the quotient, since the reader opens
both to their carrier. Each `rational_...` Law with a written proof cites one
`ratio_...` Law over pairs, whose body may observe them.

## Reals

`@R` needs regular Cauchy sequences: functions `@Fn<@N, C>` into the
rational carrier restricted by a regularity predicate, under the Pi-1
relation `forall(@N k){|x(k) - y(k)| <= 2/(k+1)}`. QR1 admits an `fn`
carrier, but the restriction needs a subtype over a function carrier, which
SCHEMA-031 does not admit (a subtype carrier is an ordinary value type).
Folding regularity into the relation makes it only a partial equivalence.
The smallest general extension is a subtype over a function carrier,
observed through `value` and then through its calls (SCHEMA-068). Its cost
is typing and replay code in the reader; nothing in the kernel. Until the
maintainer decides it, `@R` stays refused by name. What would derive then:
the ordered field Laws pointwise with explicit moduli, and completeness for
Cauchy sequences of reals with an explicit modulus, not the least upper
bound property, which needs moduli chosen from existence proofs (SCHEMA-040).

## Alternatives

- Extending the scalar certificate to tuples and quantified relations
  duplicates the typed reader: two mechanisms would state one meaning.
- A quotient as an axiomatized type with a projection and a lifting
  principle adds trusted constants; the setoid reading adds none.
