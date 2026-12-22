---
name: cppl-prove-code
description: Diagnose C++L proof failures and UNRESOLVED obligations, construct explicit evidence, repair contracts and invariants without weakening intent, and verify fixes with the compiler.
---

# Discharge proof obligations

Read the application rules and identify the CPPL build with `cppl --cppl-version`.
Find its matching developer guide (sections 5, 10, 11, 18), specification,
grammar, status and trust model in the CPPL checkout or its corresponding source
revision at https://github.com/MattCCC/cppl. Never infer support from the language
specification alone.

## Diagnose before editing

1. Reproduce the failing translation unit with exactly the original C++ standard,
   include paths, macros, target, imports and semantic flags. Use the project's
   real compile command as the source of truth.
2. If supported by the installed version, prepend `check`, `prove` or `explain`
   to the compiler arguments after `cppl`. Drop artifact-emitting CPPL flags for
   those read-only commands. For one obligation use
   `cppl explain --cppl-obligation=<id> ...`, with the actual reported ID and
   original source arguments. Capture goal, hypotheses, source location, status,
   reason, and any counterexample. An absent counterexample is not proof.
3. Classify the failure: false requirement or implementation; missing caller or
   path fact; incomplete invariant; undefined machine operation; missing memory
   capability or stale state; insufficient evidence/automation; unsupported
   semantic construct; unavailable or incompatible artifact; resource limit;
   compiler defect. Distinguish parse/build errors from proof rejection.
4. Check whether a counterexample is legal under the intended precondition and
   actual C++ semantics. A genuine counterexample requires a semantic fix, not
   a different tactic. If the requirement itself needs revision, explain the
   change and obtain authorization rather than silently editing it.

## Construct evidence

- Start with a simple correct implementation and existing automated checking.
- Derive facts from preconditions, branch conditions, established callees and
  supported proof rules. For a useful intermediate fact, state a reusable Law
  or use documented proof commands (`refl`, `exact`, `apply`, `rewrite`, etc.)
  only where their premises and syntax are supported. `assume` introduces facts
  only according to the proof rule; it does not create an axiom.
- Separate mathematical identities from machine arithmetic. Prove conversions
  and intermediate bounds before relying on mathematical identities.
- For loops, check initialization, preservation and exit implication of each
  invariant; account for every continuing path. If termination is required,
  establish the well-founded measure and its strict decrease separately.
- For recursion/induction, follow the documented base and step obligations;
  never use the theorem itself as an unproved premise. For existential claims,
  supply a valid witness using supported syntax. For case decomposition, cover
  all actual states or prove each omitted state impossible.
- For storage, prove access validity and relevant value facts independently;
  re-establish facts after possible aliasing, writes, moves or lifetime changes.
- Prefer a small semantically equivalent refactoring to clever uncheckable proof
  tricks. If the verified subset or limits block sound proof, report the exact
  blocker; do not silently downgrade verification or modify the checker.

## Recheck

Treat generated proof steps and solver output as candidates. Use only inputs
documented for this compiler. Where the build emits replayable proof evidence,
use the matching `cppl-recheck` and report its result separately from source
correspondence and the build's trust closure.

Run the original verification again, inspect all affected obligations (not just
the original one), and compile with trust reporting. Check caller contracts and
all changed units. Add regression tests and an appropriate negative check that
fails for the intended property. Keep tests and sanitizers; they check different
failure modes. Do not use a warning-free build, solver answer, runtime test or
AI reasoning as evidence of `PROVEN`.

Do not add trusted premises, weaken claims, restrict valid inputs, insert unsafe
boundaries, disable obligations or increase limits simply to get a green result.
If the proof remains blocked, provide the actual status and attempted repair.
