# RFC 0024: Proof `let`

## Status

Accepted for the next language version. Implemented as `PROTOTYPE`
(`STATUS.md`, Core language status, "proof `let`"). `SPEC.md` and `GRAMMAR.md`
are frozen at C++L 1.0.0 (`STATUS.md`, "V1 closure: stability"), so the text
under "Normative text" below is merged into them when the version that carries
this RFC is cut, together with their recorded digests. Until then this RFC is
the normative statement of the construct, and the implementation follows it.

## Summary

`let h : P = e;` and `let h : P = { ... }` establish an intermediate
proposition `P` inside a proof body and name it `h` for the statements that
follow. `P` is proven either by named evidence, used as `exact` would use it, or
by a nested body that closes `P` as a goal of its own. The statement adds no
proof rule: it elaborates to implication introduction under implication
elimination, `(fun h : P => rest) e`, so the kernel checks the evidence for `P`
and its use alike.

## Motivation

A proof body is goal-directed. `exact`, `apply`, `rewrite`, `assume` and
`contradiction` each act on the current goal, so a fact the proof needs on the
way must already be a proof declaration of its own, or be reached by `apply`
leaving it as a premise in exactly the order the lemma states. A proof that
needs one lemma's conclusion to rewrite another goal, or the same intermediate
fact in several places, has to be split into declarations that exist only to
name a step. Forward reasoning, stating a fact, proving it and then using it, is
how such proofs are written, and every proof assistant offers it (`have`,
`assert`, `let`).

## Goals

- Forward reasoning inside a proof body, with the intermediate proposition
  written by the author and checked against its evidence.
- No new kernel rule, no change to the core, no new trust.
- The evidence for `P` written either as a reference or as a nested proof.

## Non-goals

- Term-level `let` in specification expressions or in contracts.
- A `let` whose proposition is inferred from its evidence: `P` is always
  written, so what the proof relies on is visible where it is relied on.
- Existential elimination (`obtain`), which needs existential propositions
  (RFC 0023).

## Proposed syntax

```ebnf
proof-statement ::= ... | let-statement
let-statement   ::= "let" identifier ":" specification-expression "="
                    (evidence-reference ";" | proof-body)
```

A specification expression never contains a bare `=`, so the first `=` outside
brackets ends the proposition.

## Static semantics

Let the current goal be `G`, possibly leading with quantifiers over the
proof's parameters. The statement introduces those quantifiers, as `assume`
does, and states `P` under them.

1. In the first form, `e` is resolved like the evidence of `exact`: a premise
   bound earlier in the body, a proof declaration or a trusted law, instantiated
   at its arguments. Its proposition must be `P` up to definitional conversion.
   Premises it leaves are not discharged: a `let` whose evidence has premises
   uses the second form with `apply`.
2. In the second form the body is checked against goal `P` with every premise
   standing at the `let` in scope. The body ends with the statement that closes
   `P`; a statement after it is refused.
3. The statements after the `let` are checked against `G` with `P` standing as
   a premise named `h`, to the end of the enclosing block.
4. `h` is not in scope in its own evidence or body. A premise bound inside the
   body is not in scope after it.

The evidence built is

```text
ImplicationElimination(P -> G, ImplicationIntroduction(P, rest), evidence(P))
```

closed over the introduced quantifiers. Both introduction and elimination are
existing kernel rules (`KERNEL.md`), mechanized in `formal/coq`.

## Runtime semantics

None. Proof bodies are erased with their declarations (`SPEC.md` ERASE).

## C++ interoperability

`let` has meaning only at the start of a statement in a proof body. No C++
program contains a proof body, so no C++ program changes meaning. The
proposition is ordinary C++ resolved by Clang through the projection, like
`assume`'s.

## Safety

Refused: a proposition the evidence does not prove; a body that leaves `P`
open; a statement after the one that closes `P`; naming `h` inside its own
evidence; naming a body's premise after the body; a `let` without `=` and its
evidence.

## Trust impact

None. The statement elaborates to evidence the kernel checks. Evidence for `P`
that rests on a trusted law carries that dependency into the claim
(`TRUSTED-006`), so the trust report counts the claim as relative to that law.

## Erasure

The statement is part of a proof body and is erased with it.

## Diagnostics

```text
error [proof-failure]: 'lemma' does not prove what 'h' states
  note: it establishes (x == 0 -> identity(x) == 0), and 'h' states identity(x) == 0
error [proof-failure]: 'h' is already established before this statement
error [elaboration]: no proof or assumed premise named 'k' is in scope here
error [cppl-syntax]: 'let' names a proposition and its evidence, as in
  'let h : a == b = lemma(a);' or 'let h : a == b = { ... }'
```

## Alternatives considered

- `have h : P;` leaving `P` as the next goal, closed by the statements after
  it. Rejected: where the proof of `P` ends and the use of `h` begins would be
  implicit in the statement count.
- A kernel `cut` rule. Unnecessary: implication introduction and elimination
  already express it, and a new rule would need a new core version and a new
  Coq model.

## Normative text

Merged at the version cut:

- `SPEC.md` WORD-002: add `let` to the list of proof-statement words.
- `SPEC.md` 15.6, a new subsection 15.6.7 `let`:

  [PROOF-012] `let h : P = evidence;` requires `evidence` to elaborate, after
  valid instantiation and definitional conversion, to `Proof<P>`.
  `let h : P = { ... }` requires the statements of its body to close `P` as a
  goal of their own, the last of them closing it.

  [PROOF-013] After `let`, the current goal is unchanged and `h` names `P` in
  `Γ` to the end of the enclosing block. Where the current goal leads with
  quantifiers, `let` introduces them first, so `P` may mention the proof's
  parameters.

  [PROOF-014] `let` MUST NOT manufacture `P`. It MUST elaborate to implication
  introduction and implication elimination, and introduces no rule and no trust
  of its own.

  [PROOF-015] `h` is not in scope in its own evidence or body, and a premise
  bound inside the body is not in scope after it.

- `GRAMMAR.md` 5: the `let-statement` production above, and a subsection 5.10
  stating rules 1 to 4 of "Static semantics".
