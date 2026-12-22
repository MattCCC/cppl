# CPPL Agent Skills

Reusable skills for writing **applications and libraries in C++L**, the C++
language extension of [CPPL](../README.md), not for changing the CPPL compiler. They follow the [Agent Skills format](https://agentskills.io/specification)
and are written for both humans and coding agents.

## Choose a skill

| Skill | When to use it |
| --- | --- |
| [cppl-write-code](cppl-write-code/SKILL.md) | Implement features and express correct contracts, Laws, refinements and invariants. |
| [cppl-prove-code](cppl-prove-code/SKILL.md) | Diagnose failed obligations, construct evidence and repair code without weakening specifications. |
| [cppl-migrate-code](cppl-migrate-code/SKILL.md) | Adopt C++L incrementally for explicitly selected units. |
| [cppl-review-code](cppl-review-code/SKILL.md) | Review a developer change, its contracts, defined behavior, proof evidence, trust closure and coverage. |
| [cppl-build-code](cppl-build-code/SKILL.md) | Integrate the compiler, multi-unit verification, artifacts and CI. |

Use the most relevant skill first; load another only when its workflow is
needed. The repository's `.agents/skills/` are separate workflows for compiler
maintainers. They are not required to use C++L in an application.

## Install in your application project

Choose a CPPL release or exact source commit that matches the toolchain you use.
Obtain these directories from that revision (not an unrelated moving branch).
Copy the five listed `SKILL.md` files and `cppl-write-code/references/patterns.md`, preserving their paths,
into the project's skill discovery location:

| Client | Project-local destination |
| --- | --- |
| Codex | `.agents/skills/` |
| Claude Code | `.claude/skills/` |
| Other Agent Skills clients | The skill directory configured by that client |

`cppl-dev` ([README](../tools/cppl-dev/README.md#agent-skills)) copies them from a
checkout, never over a skill that is already there, and later updates or removes
them:

```sh
cppl-dev skills install path/to/project claude --from="$CPPL_SOURCE/skills" # or codex
```

For manual installation use the same six files from the matching revision.

Keep the matching CPPL documentation available locally, or tell the agent which
release/source revision to consult. Do not copy the compiler repository's
`AGENTS.md` into the application as its policy. Your application's own policies
remain in force. Skills grant no permissions and add no runtime dependencies.

## Try it

Ask your agent to use `cppl-write-code` to implement a bounded integer function,
prove its intended behavior, and run a positive and negative check. Use
`cppl-prove-code` when an obligation fails and `cppl-review-code` before merging.
See [evaluation cases](EVALS.md) for a reproducible evaluation protocol.

## Version and authority

These skills target the C++L 1.2.0 specification. Support varies by actual
compiler build. They are non-normative: consult the matching revision's
[specification](../docs/SPEC.md), [grammar](../docs/GRAMMAR.md),
[developer guide](../docs/DEVELOPER_GUIDE.md), [status](../docs/STATUS.md),
[trust model](../docs/TRUST.md), [compatibility](../docs/COMPATIBILITY.md) and
[installation guide](../docs/INSTALL.md).

A skill is not a checker. A successful compilation is not by itself a proof of
all application behavior. Only accepted evidence supports a `PROVEN` claim,
relative to the stated trust closure. CPPL's current production-readiness and
platform limitations remain those of the matching `STATUS.md` and `TRUST.md`.

When updating the pack, update affected examples and run the evaluation cases
against the target compiler. Keep skills concise; place detailed material in
references or the existing authoritative documentation. Do not mirror the
entire language specification into prompts.
