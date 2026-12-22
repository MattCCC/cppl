# Where CPPL is heading

The goal is to make more real C++ code provable while keeping the existing runtime and toolchain. Soundness comes before breadth.

## The core workflow

The project has built its V1 workflow around Laws, proof obligations, mechanically checked evidence, proof erasure and native C++ compilation. Subsequent versions extend the verified subset rather than replacing that architecture.

## What the project is working towards

| Direction | Why it matters |
| --- | --- |
| Stronger assurance | Make the checking rules and their implementation easier to audit, test and justify. |
| Wider C++ coverage | Let developers prove properties of more real functions, types and standard-library interactions. |
| Memory safety | Reason about valid access, object lifetimes and ownership under explicitly defined profiles. |
| Interoperability | Compose guarantees across translation units, libraries and native build systems with visible trust boundaries. |
| Developer experience | Improve diagnostics, editor tools, examples and the experience of introducing proofs incrementally. |
| Further languages (long term) | Keep CPPL VIR, the CPPL Kernel and CPPL Math independent of any one source language, so that a future language frontend could share them. Each frontend would need its own semantics and refinement obligations. C++L is the only frontend today. |

These are directions, not release dates or guarantees of implementation. The official roadmap and status matrix distinguish completed work, partial implementations and proposals.

## Planned release checks

- **1.8.0** combines incremental and parallel verification with local caching,
  proof reuse and rechecking of transported evidence and external solver
  certificates. Language-independent interfaces let external authors, including
  AI tools, inspect machine-readable obligations, proof states and dependencies.
  The kernel checks the evidence.
- **1.9.0** covers platform and upgrade compatibility, authenticated interfaces
  and evidence, independent technical review and toolchain qualification.
  Application certification requires a separate assessment.
- **2.0.0** requires the earlier gates together on one commit and independent
  rechecking of a substantial build from source through evidence. Reviewers
  must account for residual trust in correspondence, erasure and native tools.

## How ideas become language features

Significant syntax, semantics or proof-rule changes go through an RFC. A proposal explains the problem and its intended behavior. Tests and evidence then establish what the implementation actually supports. An accepted RFC is not the same as a shipped feature.

Browse the [RFC archive](/rfcs/) to understand the decisions, or the [implementation status](/docs/status/) to see the practical limits.

## How you can help

Try a small example from your own C++ project, report an unexpected rejection or confusing diagnostic, and suggest an improvement with a reproducible case. See [Contributing](/docs/contributing/).
