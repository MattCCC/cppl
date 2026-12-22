# RFC 0064 — Quotient types in typed Law units

## Status and scope

Implemented in part for C++L 1.2.0 as SCHEMA-086 to SCHEMA-088, with these
differences from the design below. The reader finds the equivalence and
independence claims by comparing each opened statement with the prefix claims,
and the declaration states them as Laws of the unit, so a claim that is not
proven fails the unit. `pair(a, b)` is non-dependent: both components have
ordinary types. Quotients are closed (no static parameters), lifts bind values
only, and a quotient type inside a function type or a collection is refused.
A definition may return a dependent pair. The Rocq counterparts of QR2 to QR6
and of the pair rules are in `TypedLawReplay.v`, so the reference checker
decides a Law over quotients again. `@Q` and `@R` stay refused.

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

A type refers to a declaration by its ordinal among the quotient
declarations read so far and instantiates its static binders:

```text
(quot k A...)
```

A lift is an ordinary `(definition name_f (context ...) U F)` whose context
contains one or more binders of a `quot` type. In `F` such a binder has the
carrier type of its quotient: the body sees the representative.

### Reader rules

- QR1. A `quotient` declaration is well formed when its context is, `C` is an
  ordinary value type, a `subtype`, a `sigma` or an `fn` under it, and `R` is
  a proposition under the context and two binders of type `C`.
- QR2. The declaration is usable only after three typed Law claims in the
  prefix whose statements are exactly, over the static binders and fresh
  carrier binders, `R(x,x)`, `R(x,y) ==> R(y,x)` and
  `R(x,y) && R(y,z) ==> R(x,z)`. The reader rebuilds each statement from the
  declaration and compares it byte for byte, as `quotient()` does for the
  scalar group. They are ordinary typed Laws: automation or a written proof
  (SCHEMA-070) proves them.
- QR3. `(quot k A...)` is well formed when `k` names a usable declaration
  and `A...` match its static binders. It is admitted as the type of a direct
  Law parameter, of a lift parameter and of a definition or lift result, and
  as the result of a function signature. It is refused by name everywhere
  else: collection elements, map keys and values, subtype carriers, pair
  components, family results, dictionary fields and the domain of a function
  signature. A function from a quotient would owe a respect Law at every
  instantiation; that is a later extension, not an implicit premise.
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
  and a quotient value as a choice guard operand are refused by name.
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

## Grammar

- `pair(a, b)`: the dependent pair constructor, the inverse of `fst` and
  `snd`. It is checked against an expected `@Sigma(A x){B}`: `a` against `A`
  and `b` against `B` with `x` replaced by `a`. The expected type is the
  declared result of a definition or lift, or the parameter type of the
  argument position. Without one it is refused by name.

## Rationals

`@Q` is the library quotient `Frac` above: a numerator of `@Z` and a
denominator `d + 1` for `d` of `@N`, so every representative has a positive
denominator by construction and no subtype is needed in a pair component.
Equality is cross multiplication. Addition, multiplication, negation and
order are lifts with their independence Laws; the kernel proves cancellation
by a positive factor and positivity of products one step at a time, so the
equivalence and independence Laws are written proofs (SCHEMA-070).
Division owes a nonzero divisor. `@Q(n)` embeds an integer as `(n, 0)`.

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
