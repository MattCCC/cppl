---
name: cppl-migrate-code
description: Incrementally adopt C++L in existing C++ applications or libraries while preserving native behavior, APIs, ABI and tests. Use for migration planning or introducing verification to legacy code.
---

# Migrate existing C++ to C++L

Read the project's rules and identify the compiler version, platform, C++ mode,
standard library, dependencies and build commands. Consult the corresponding
CPPL `INSTALL.md`, `COMPATIBILITY.md`, `STATUS.md`, `DEVELOPER_GUIDE.md`,
`SPEC.md`, `GRAMMAR.md` and `TRUST.md` in its matching checkout (upstream:
https://github.com/MattCCC/cppl). Distinguish supported ordinary C++ from the
smaller implemented verified fragment.

Work only on explicitly selected verification units. If none are named,
propose a small candidate and agree on its scope before editing. Inspect
dependencies as needed and report follow-up units separately.

## Baseline and select

1. Record the existing build configuration, tests, observable behavior, API/ABI
   and any existing sanitizers or security checks. Reproduce the baseline.
2. Try ordinary supported C++ with the matching `cppl` toolchain; do not add
   annotations to solve unrelated compiler/SDK compatibility problems. Retain the
   production build path until equivalence and platform support are established.
3. Select a bounded, high-value verification unit: arithmetic, a parser decision,
   validated index, state transition or other domain invariant. Prefer a leaf
   with well-defined semantics and modeled dependencies over a whole subsystem.
4. Map callers and external input. Determine what must be proved, what must be
   validated at runtime, which code remains ordinary C++, and which external
   facts require explicit trust. Do not label ordinary code verified.

## Migrate a vertical slice

- Express existing requirements with `verified` contracts and Laws; use
  `cppl-write-code` for the implementation and `cppl-prove-code` for obligations.
- Preserve valid inputs, error handling, runtime side effects, ownership, object
  lifetimes, public signatures, layout and native calling conventions unless
  the user explicitly approves a change.
- An erased precondition cannot protect a legacy caller. Prove callers when
  supported, or enforce and test actual boundary validation in runtime code.
- Keep unsupported code outside the intended verified subset, clearly marked in
  the coverage inventory. Do not turn verification off for an already promised
  property or hide a gap behind a new trusted contract.
- Retain all existing tests, fuzzing, sanitizers and review gates. Compare native
  behavior, including errors and relevant performance; inspect exported symbols
  and layouts when an ABI guarantee matters.
- Integrate the verified target into CI using `cppl-build-code`; do not present
  an optional target that never runs as an enforced guarantee.

## Report the selected scope

Track each unit, its intended properties, actual compiler verdicts, trusted
premises, ordinary/unverified regions, runtime checks, unsupported features and
next dependency. Explain how a separately selected next unit would
extend the verified call graph. Escalate unsupported semantics honestly; do not
modify compiler internals as part of application migration.

Deliver the migration diff, actual verification and runtime test results,
behavior/ABI comparison where relevant, and remaining assurance gaps. A
migration is complete only to its stated scope, not necessarily whole-program
verification or memory safety.
