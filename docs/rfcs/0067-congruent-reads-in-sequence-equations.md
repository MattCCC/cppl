# RFC 0067 — Congruent reads in equations of collection constructions

## Status and scope

Accepted for C++L 1.2.0. SPEC SCHEMA-094 states the rule. No syntax
changes. The trusted reader of typed evidence gains one checked reading,
with its Rocq soundness theorems in `formal/rocq/TypedLawReplay.v`
(section `ReadCongruence`). Nothing under `kernel/` changes, and no axiom,
trusted Law or trusted step is added.

## Motivation

`==` with a collection construction is extensional (SCHEMA-085,
CXXTYPE-016): for sequences, equal sizes and equal reads at every index
below both sizes. The encoder already writes that meaning, and the model
already proves it is equality of lists without an axiom
(`collection_sequence`). What the reader lacked was a way to prove the
reads equal. Each read of a construction becomes the cases of its meaning
(SCHEMA-085), so a leaf of the proof compares two reads of the operand
sequences at index terms, under the conditions of its cases:

```cpp
law concat_assoc(@Type T, @Seq<T> s, @Seq<T> t, @Seq<T> u)
    proves(concat(concat(s, t), u) == concat(s, concat(t, u)));
```

One leaf is `!(i < size(s) + size(t)) ==> ... ==> u[i - (size(s) +
size(t))] == u[(i - size(s)) - size(t)]`. At an element type without a
scalar reading the scalar reading refused every such equality that no
equation in force gives ("unproved non-scalar observation equality"),
and at a scalar element type it kept the two reads as unrelated values.
Concat associativity, the reverse of a concat, concat with an empty
sequence, `update` beyond the size, two commuting updates and the fusion
and identity of `transform` under a pointwise premise were not proven.

## Design

The scalar reading of a typed Law (SCHEMA-068) gets a congruent variant,
selected by the second bit of the `numeric` slot of the certificate
(`(numeric 2 ...)`, `(numeric 3 ...)` with mixed observations). The plain
reading is unchanged. In the congruent reading:

- R1. An equality at a type without a scalar reading that the sequent
  requires (positive position) and that no equation in force gives is
  replaced by a condition that implies it: for two reads of collections
  that the equations in force equate, the equality of their indices or
  keys; for two calls of one function parameter, the equality of each
  pair of differing arguments; for a side that is one side of an instance
  of a universal equation in force, the condition for the other side of
  that instance, at most four instances deep; and falsity otherwise. An
  operand pair of a scalar type is compared as scalars; another pair
  recursively by the same rule. A read's witness is no operand: inside its
  bound a read has one value whatever shows the bound. An equality that
  the sequent assumes or decides (under `<==>`) still needs an equation in
  force.

  An instance is exact. The binders of the universal equation take the
  terms that make its side the given side, each of its binder's type in
  the context of the sequent; the reader then computes the instance as the
  `instance` edge of SCHEMA-091 computes it and compares its side with the
  given side again. A term taken from under a binder of the given side
  (the body of a lambda, the arm of a `match`) either does not type in the
  context or reads another variable there, and gives no instance.

  The search is bounded for the whole sequent, in nodes of the terms it
  compares, matches and builds (`kNodes * 4096`). Past the bound the
  certificate is refused ("congruent equality search limit"); it is never
  read as proven.
- R2. Each scalar read is related to every earlier scalar read of an
  equal collection: `i == j ==> s[i] == s[j]` is added to the facts.
- R3. A conjunction is split into branches only where a branch would
  bring a universal onto its positive prefix (SCHEMA-068); the
  observation reading decides the other conjunctions at once.

The equality search of the structural reading (SCHEMA-029) also treats a
read as a function of its collection and its index.

The driver chooses the congruent reading only after the plain scalar
reading and the structural reading failed, and only when the plain one
stopped at such an equality ("unproved non-scalar observation equality"),
at its branch bound, or, beside an assumed quantifier, at its reading
without SCHEMA-068 ("expected a scalar proposition under observation").
It keeps the congruent certificate only together with a proof of its
claim that the kernel accepts, found when the Law is emitted or imported
with the Law. Falsity for an equality that nothing relates makes the
claim of a Law that does not hold unprovable, so without that proof the
Law keeps its plain certificate and is refused exactly as before, by the
reason of the plain reading. Every Law that was proven before is proven
by the same certificate.

## Soundness

```coq
Theorem sufficient_sound : forall fuel a b,
    cgholds (sufficient_condition fuel a b) -> cgden a = cgden b.
Theorem read_congruence : forall s s' i i',
    cgden s = cgden s' -> cgden i = cgden i' -> cgden (CgRead s i) = cgden (CgRead s' i').
Theorem read_witness_irrelevant : forall (A : Type) (xs : list A) i (d d' : A),
    i < List.length xs -> nth i xs d = nth i xs d'.
Theorem sufficient_strengthening : forall (H C E : Prop), (C -> E) -> (H -> C) -> H -> E.
```

`sufficient_condition` is the rule R1 over terms of reads and calls, for
any meaning of a read and of each function, any relation `same` that
implies equality (the paths of `path_sound`), any choice of the operand
pairs compared directly and any list `instances` of terms equal to the
given one (`instances_sound`). The reader's instances meet that
hypothesis by `premise_instance`: each is the universal equation in force
at terms of its binders' types, computed by substitution and compared
with the given side. A required equality replaced by a condition that
implies it makes the sequent stronger (`sufficient_strengthening`); R2 adds
only facts that hold (`read_congruence`); R3 changes the shape of the goal,
not its meaning (`branch_split_sound`).

## Alternatives

- An extensionality edge for `s == t` at a sequence type. The goals above
  are not equalities at a sequence type: the encoder already reads `==`
  with a construction extensionally. An edge would move the problem to the
  same read equalities.
- Proving index arithmetic as written facts in a Law body. Facts with a
  universal over the index are weakened in the scalar reading and do not
  reach the read equalities.

## Limits

An equality of two sequence parameters that no construction reads, such as
the conclusion `t == u` from `concat(s, t) == concat(s, u)`, is still an
equality at a sequence type: the reader proves it only from an equation in
force or from a universal premise over the reads (SCHEMA-029,
CXXTYPE-016).
