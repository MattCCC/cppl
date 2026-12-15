---
name: cppl-write-code
description: Write application or library code in C++L, including verified functions, contracts, Laws, refinements, invariants and defined C++ arithmetic. Use for new features, bug fixes or C++L code generation.
---

# Write correct C++L

C++L preserves supported C++ runtime semantics and adds a compile-time proof
layer. Write the intended behavior first, then its implementation and evidence.
The compiler and kernel, not the agent, decide which obligations are proven.

## Establish the environment

- Read the application's instructions and existing build/test conventions.
- Identify the actual compiler (`cppl --cppl-version`), C++ standard, target and
  build flags. Locate documentation for that exact release or source revision.
- Use `docs/SPEC.md` for meaning, `docs/GRAMMAR.md` for syntax,
  `docs/DEVELOPER_GUIDE.md` for recipes, `docs/STATUS.md` for implemented coverage,
  and `docs/TRUST.md` for assurance. These are in the matching C++L checkout
  (upstream: https://github.com/MattCCC/cppl). Do not use a newer spec as proof
  of support in an older binary. If matching documentation is unavailable,
  restrict work to confirmed syntax and report the limitation.
- For a small supported example and commands, read [patterns](references/patterns.md).

## Implement

1. Identify domain, valid inputs, invalid-input behavior, observable outputs,
   state changes and relevant nonfunctional constraints. Preserve the user's
   requirements, existing public API and behavior unless changes are authorized.
2. Select the property to verify. Use `verified` functions with `expects` for
   real caller obligations and `ensures` for normal-return guarantees; use Laws
   for reusable propositions. Make contracts nonvacuous and useful to callers.
   `pure` is not a replacement for `verified` or evidence of total correctness.
3. Keep runtime code idiomatic C++. Use refinements when a property should
   follow a value, and loop invariants and termination measures where relevant
   and supported. Check the guide and status before using these constructs.
4. Check every reachable return, call precondition, mutation and relevant
   operation's defined-behavior conditions. Model the actual C++ types and
   conversions, not idealized mathematical arithmetic. Cover signed overflow,
   unsigned wraparound, division by zero, signed minimum divided by -1, shifts,
   narrowing, and floating-point edge cases when applicable.
5. For memory, consider initialization, bounds, object lifetime, provenance,
   aliasing and capabilities separately. Non-null does not mean readable or
   writable. A cast does not establish a proof. Use only supported documented
   memory constructs; never claim whole-program memory safety from local checks.
6. Validate external input with intentional runtime control flow before crossing
   a verified boundary. A contract is not an implicit runtime guard. Ensure
   ordinary C++ callers also respect the verified function's preconditions.
7. Run the actual compiler and tests. For an obligation failure, use
   `cppl-prove-code`; for cross-unit interfaces or build flags, use `cppl-build-code`.

## Non-negotiable assurance rules

- Do not invent C++L keywords, tactics, types, capabilities or compiler flags.
- Do not narrow a public input domain, weaken a postcondition, remove an
  obligation or make an impossible precondition to force acceptance.
- Do not introduce `trusted`, `unsafe`, runtime validation, unverified calls or
  disabled verification as a workaround for a proof failure. Legitimate new
  boundaries need independent justification, explicit reporting and approval
  when they change the agreed assurance policy.
- `assume` is not a license to assert a fact from nothing. Follow its proof
  semantics; the kernel must check evidence and its premises.
- Do not make runtime behavior depend on ghost or erased proof information.
- Never change the compiler, kernel, standard-library models or verifier limits
  to make application code pass.

## Definition of done

Run verification using the intended compiler flags; inspect individual verdicts
and trust dependencies. Test nominal, boundary and invalid-input behavior and,
where feasible, a negative variant that must fail for the intended obligation.
Keep negative variants out of production sources. Report what is verified, what
is merely compiled/tested, trust boundaries, partial versus total correctness,
and any unsupported or unexecuted checks. Do not claim `PROVEN` without observed
acceptance or claim production readiness from a skill.
