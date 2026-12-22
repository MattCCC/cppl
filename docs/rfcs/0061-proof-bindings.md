# RFC 0061 — Inferred proof bindings and value bindings

## Status and scope

Accepted for C++L 1.2.0. [SPEC §15.6.7](../SPEC.md#1567-let), PROOF-012 to
PROOF-019, states the rules; GRAMMAR.md 5.10 gives the syntax. It extends the
`let` statement of RFC 0024. No proof rule, kernel construct, evidence format
or VIR node changes: `let h = e;` elaborates to the `LetStep` that
`let h : P = e;` elaborates to for the proposition `e` establishes, so its
obligation, evidence and certificate are those of the written form.

## Motivation

Writing `P` is redundant where the evidence fixes it:
`let h : f(x) == g(x) = lemma(x);` repeats what `lemma` states at `x`. A proof
also often names a term it uses several times; without a binding it repeats
the term in every statement.

```cpp
proof twice_at_zero_holds(unsigned x)
    proves (twice_at_zero(x))
{
    assume h : x == 0u;
    let inner = identity_at_zero_holds(x);
    let z : identity(x) == 0u = {
        apply inner;
        exact h;
    }
    rewrite z;
    refl;
}
```

## Design

**Syntax.** `let h : P = e;`, `let h : P = { ... }`, `let h = e;` and
`let s : D = init;`. The first `=` outside brackets that is no part of `<==>`
ends the annotation, so it may hold comparisons, shifts, equivalences and
lambda captures. `let h = { ... }` is refused: a body proves a written
proposition. `const` keeps its C++ meaning and begins no proof statement. The
syntax tree keeps `ProofStatementKind::Let`; an empty proposition span at the
`=` marks the inferred form, and `value` holds every right-hand side but a
body.

**Meaning without `P`.** Elaboration computes `P` from the evidence alone: a
premise's or earlier binding's proposition, or a proof declaration's or Law's
statement, closed over its parameters, its premise placed as an implication in
front, and instantiated at the arguments in order through implications as
`exact` instantiates (PROOF-016). A Law's premise is left out once every
parameter has an argument, so it becomes an obligation in the binding's scope.
A Law proven by its own body is read as any Law is: `let h = L;` states its
premise in front of its conclusion, never the conclusion alone.
The binding is then checked as `let h : P = e;` for that `P`. Nothing is
adapted to a later goal; a proposition the elaborator cannot restate in the
binding's scope is refused with a request to write it.

**Value bindings.** `let s : D = init;`, `D` a mathematical type, names a term:
later statements of the block read `s` as `init`, substituted without capture.
It is no premise, no claim and no runtime object. A `let` without an
annotation is always a proof binding; no type is inferred. In a proof of a C++
proposition the substitution reuses what case binders and predecessors use:
Clang resolves `init` once in the binding's scope, every later statement of the
block declares `s` as a parameter of type `D`, and elaboration reads that
parameter as the resolved `init`. `init` must have the type `D` itself, which
Clang resolves from the annotation. No step is emitted, so the evidence is the
one of the proof written with `init` in place of `s`, and each statement that
reads `s` owes the definedness of `init` where it stands.

**Scope.** A premise bound before an induction is restated in each arm; one
that mentions the induction's subject is refused there (INDUCT-005). A name
bound earlier in the proof cannot be bound again, and `h` is not in scope in
its own evidence or body.

**Erasure.** A binding is part of a proof body and is erased with it; erasure
is byte-identical to the program without proofs up to whitespace.

## Alternatives

A C++ declaration spelling such as `const proof h = e;` would make `const`
mean a logical binding in one place and an object qualifier everywhere else;
`let` is the binding of mathematics and logic. Inferring `P` in the kernel
would make the kernel trust elaboration; computing it before the obligation
keeps the kernel check unchanged.

## Limits

An inferred proposition is computed for the constructs a proof statement's VIR
can restate (parameters, literals, calls, arithmetic, comparisons, projections,
quantifiers and connectives); others need the written form. Qualified Law
names stay refused (LAW-008); qualified proof names are accepted. In the proof
of a C++ proposition the type of a value binding is a domain written with `@`;
a plain C++ type after `:` is read as a proposition. A value binding that
shadows a parameter, or a name read outside its scope, is refused by Clang at
the name, as every other C++ name is.
