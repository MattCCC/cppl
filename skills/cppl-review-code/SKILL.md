---
name: cppl-review-code
description: Review C++L application code and proof claims for incorrect contracts, vacuous proofs, undefined behavior, trust leaks, missing verification coverage and misleading assurance reports.
---

# Review application code and proof evidence

Limit the review to the requested change or units and the dependencies needed
to assess their contracts, evidence, trust closure and coverage. Report gaps
outside the reviewed scope without extending the review to the whole project.

Review runtime implementation and proof intent independently. Read project
requirements and the actual diff; identify the compiler version and matching
`SPEC.md`, `GRAMMAR.md`, `STATUS.md`, `TRUST.md` and `DEVELOPER_GUIDE.md` in
its source checkout (upstream: https://github.com/MattCCC/cppl). Do not assume
that a `verified` keyword or successful compile covers the whole program.

## Audit the claim

- Does each contract state the real requirement or only an easy consequence?
  Can its precondition be satisfied by intended callers? Is a previously valid
  input excluded? Are quantifiers, refinements, and mathematical models correct?
- Are all normal return paths covered? What is promised about exceptions,
  non-returning paths, effects and termination? A normal-return theorem may be
  partial correctness, not a termination guarantee.
- Are call preconditions proved, and are postconditions used only where valid?
  Check ordinary C++ entry points, external input, FFI and separate compilation.
- Inspect actual C++ types, intermediate conversions, arithmetic, object
  lifetime, bounds, initialization, capabilities, aliases, moves, mutation,
  floating-point behavior and concurrency when relevant. Do not assume models
  for unsupported constructs or standard-library functions.
- Does runtime behavior remain independent of erased proofs? Check runtime
  validation, side effects, errors, ABI and relevant behavioral regressions.

## Audit evidence and trust

Reproduce the real build and inspect `cppl prove` and the real build's
`--cppl-trust-report` (or its JSON report) when supported. Review per-obligation
verdicts and transitive dependencies rather than totals alone. Preserve the
compiler's distinctions: `PROVEN`, `TRUSTED`, `RUNTIME-CHECKED`, `UNSAFE`,
`UNVERIFIED`, `UNRESOLVED` are not synonyms. A `PROVEN` claim can depend on
reported premises; absence of named trusted laws is not absence of a TCB.

Compare the old and new claim sets, scope, contract meaning, imported interfaces,
trust closure and runtime validation. Review unexpected new trusted assumptions,
unsafe operations, weakened specs, missing proof paths and skipped checks.
Check that an obligation failure actually fails the verification build. Inspect
artifact identity and link bindings when claims cross compilation units.

Review relevant positive, negative, boundary and regression tests; confirm that
negative tests fail for the expected reason. Tests and sanitizers are not formal
proof. If an actual compiler run or report is missing, mark the finding as
unverified by the reviewer rather than claiming an observed result.

## Report findings

Prioritize false acceptance, undefined behavior and misleading guarantees above
style. Each finding should give severity, file/line, intended property, observed
or inferred failure, impact and a concrete fix. Separate facts demonstrated by
compiler output or tests from review hypotheses. Include residual TCB and coverage
limits; an empty finding list is not a certification of production readiness.
