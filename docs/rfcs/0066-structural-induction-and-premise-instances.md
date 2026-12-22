# RFC 0066 — Structural induction and premise instances in mathematical Laws

## Status and scope

Accepted for C++L 1.2.0. SPEC SCHEMA-089 to SCHEMA-092 state the rules.
GRAMMAR.md 5.8 already gives the syntax of `induction`, and no production
changes. The trusted reader of typed evidence gains two checked rules, each
with a Rocq soundness theorem in `formal/rocq/TypedLawReplay.v`. Nothing under
`kernel/` changes, and no axiom, trusted Law or trusted step is added.

## Motivation

The proof statements of a mathematical Law body (SCHEMA-079 to SCHEMA-084)
are derived from claims and cuts that the reader already checks. Two kinds of
proof cannot be derived that way:

- **Induction.** `cases` on a chain type (`@inductive Count { Zero;
  Succ(Count); }`) proves that every value is `Zero` or a successor. It gives
  no hypothesis about the predecessor. The reader's automation is
  propositional with equality, and it instantiates quantified hypotheses only
  at finitely many collected terms, so a property of every value of a chain
  type, or of every `@N`, cannot be proven. A typed Law cannot use the
  `zero`/`successor` induction of concrete proofs (SPEC §21) either, so
  `induction` in a mathematical Law body was refused by name.
- **Instances at arbitrary terms.** A universal fact in scope is used through
  the automation, and the automation instantiates it only at terms that the
  reader collects. A `match`, a constructor application, a choice, `at`, a
  transport or a lambda is never collected. Inside the successor arm of
  `cases`, the predecessor is a `match` projection, so `exact s(p);` with a
  premise `s : forall(Count x){ ... }` fails there. An earlier Law has the
  checked edge `forall_elim`; a premise had none.

```cpp
@inductive Count { Zero; Succ(Count); }
law constant(@Fn<Count, @N> f, Count c)
    expects(step : forall(Count x){ f(Succ(x)) == f(x) })
    proves(f(c) == f(Zero))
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
```

## Design

### Certificate nodes

Both are terminal edges of a typed claim. They are checked after the body
steps (SCHEMA-071, SCHEMA-072) against the sequent the steps leave: context
`ctx` with `c` binders, premises `given`, goal `G`.

- `(induction 0)`, with no children.
- `(instance i t1 ... tn)`, where `i` is a position in `given` and `t1..tn` are
  written terms, 1 ≤ n ≤ 64.

The exact checks, refusal messages and sub-claim shapes are in the reader
rules below. Like `assumption` (SCHEMA-073), each edge closes its claim in the
reader, and the kernel owes nothing for the claim itself. Every proposition
the edge uses is a premise in force. It is a premise of the Law, owed where
the Law is applied, or the conclusion of an earlier claim brought in by a
lemma step and checked as its own obligation.

### Reader rules

- IR1. `induction`: `G` is `all(T, Q)`. `T` is a chain inductive (two
  variants: a nullary base and a unary self successor) or `natural`. Let
  `zero` be `ctor<0>(T)` or `nat_lit<0>`, and `succ(t)` be `ctor<1>(T, t)` or
  `add(t, nat_lit<1>)`. The reader computes `base = Q[zero]` and
  `step = all(T, Q ==> Q[x := succ(x)])` by substitution (SCHEMA-074). It
  requires both to be elements of `given`. Nothing else is accepted. An
  enumeration is refused: `cases` covers it.
- IR2. `instance`: `given[i]` is `all(T1, ... all(Tn, R))`, possibly
  interleaved with further propositions after the n-th binder. The type of
  each `tk`, read in `ctx`, is `Tk` instantiated at `t1..t(k-1)`. The
  instance, computed by the reader by substitution, is identical to `G`,
  either as it stands or after the expansion with which the reader read `G`.
  The second case covers a fact that observes its variable: at the term that
  takes its place a `match` has a constructor to select by, and the size of a
  collection term (RFC 0068) is a sum. The expansion is the one IR1 applies
  to its two premises, and a proposition has the meaning of its expansion.
  Terms of every form are accepted. They are checked exactly as the
  arguments of `forall_elim`, including their witnesses (SCHEMA-076).

### Soundness

Both rules are proven in Rocq over the reference model of the reader.
With `B` the premises of the sequent:

```coq
Theorem induction_edge : forall (B : G -> Prop) (Q : G -> nat -> Prop),
    (forall g, B g -> Q g 0) ->
    (forall g, B g -> forall k, Q g k -> Q g (S k)) ->
    forall g, B g -> forall x, Q g x.

Theorem premise_instance : forall (A : Type) (H : G -> Prop) (Q : G -> A -> Prop) (t : G -> A),
    (forall g, H g -> forall x, Q g x) -> forall g, H g -> Q g (t g).
```

A chain type is modelled as `nat`, as `chain_cases` already models it, and
`@N` is `nat`. The reference replay and the native reader must agree on every
certificate (the differential check of `formal_coq_typed_laws`). SCHEMA-063
already requires natural induction to check the motive at zero and the
successor step from the motive at an arbitrary natural. IR1 is exactly that,
for chain types as well.

### Driver

`induction v { ... }` in a mathematical Law body:

1. `v` is a binder of a chain type or of `@N`. If it is a leading binder of
   the goal, the goal is introduced up to it.
2. Generalisation: the named facts `H1..Hm` in force that mention `v` become
   antecedents of the motive, `Q(x) = H1(x) ==> ... ==> Hm(x) ==> P(x)`. Binders
   other than `v` stay fixed. A binder whose type mentions `v` refuses the
   statement.
3. The base arm (`Z`, the constant constructor as `match` names it, or `zero`) proves `Q(zero)`. It introduces the `Hi` at
   `zero` under their own names, and `v` reads as `zero` inside it.
4. The successor arm (`S(k)` or `successor(k)`) proves `forall k,
   Q(k) ==> Q(succ(k))`. It introduces `k`, then the induction hypothesis
   `Q(k)` as an unnamed fact that `assume` can name, then the `Hi` at
   `succ(k)` under their own names. `v` reads as `succ(k)` inside it.
5. The claim `forall x, Q(x)` closes with `induction` through lemma steps of
   the two arm claims. The goal follows from it by a direct claim.

`induction v;` proves both arms by direct claims. Arms obey CASE-004: each
label has exactly one arm, and there are no omissions (an omitted case of an
induction is a `contradiction` arm).

The statement proves the goal of the place where it stands: the body of the
Law, the body of a binding, or an arm of `induction`, `cases` or `decompose`.
Its sequent is that place's sequent, so an induction inside the arm of
another works over the arm's own binder or over another variable, with the
outer hypothesis among the facts it generalises when that hypothesis is
named and mentions the subject. The edge is the same: nesting needs no rule
of its own, because each claim is checked against its own sequent.

`exact s(t);`, `let h = s(t);` and `rewrite s(t);` with a fact `s` at written
terms compare the goal with the instance, as substituted and as the reader
reads it. They first ask the automation for the goal and emit `instance`
where it finds no proof. A goal that the scalar reading would leave to the
kernel is put to the kernel at once. The fact
`forall(@N x){ f(x) == g(x) }` at `a + b` thus closes `f(a + b) == g(a + b)`,
which no term that the automation collects does. Owed antecedents follow as
an ordinary claim (PROOF-016). `rewrite` also takes an earlier Law at its
arguments (through `forall_elim`) and a binding whose proposition was
inferred (SCHEMA-077): the equation is the proposition the reader computes.

## Grammar

No change. GRAMMAR.md 5.8 already has `induction identifier ;` and the arm
form. The labels are the constructor names as a `match` arm writes them (`Zero`, `Succ(k)`), for chain types, and `zero`,
`successor(k)` for `@N`, as in concrete proofs.

## Alternatives

- An induction principle as an earlier Law per type. It is circular, because
  the Law needs induction to be proven, or it is a trusted axiom.
- Instantiating premises through the automation by collecting more terms.
  Collection is a heuristic bound. An explicit edge states the term once and
  is checked once.
- An `@N` induction through the concrete path. Typed Laws never reach it, and
  one edge covers both carriers.

## Limits

Mutual and nested inductive types, measures and well-founded recursion are
not covered. The schema language has no recursive definitions (SCHEMA-006),
so recursive functions enter only as function parameters with their
equations as premises. Binders other than the subject are not generalised.
