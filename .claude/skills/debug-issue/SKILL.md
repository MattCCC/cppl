---
name: debug-issue
description: Trace a CPPL verification failure from the reported obligation to its producer.
---

Follow [AGENTS.md](../../../AGENTS.md) and the applicable maintainer skills.
Use [minimal graph output](../../../CLAUDE.md#optional-graph-navigation)
when available.

Reproduce the failure with the original flags. Use `callers_of` and
`callees_of` to trace the reported obligation to its producer. Inspect the
affected flow for the first divergence. Confirm it in the source and retain
a regression. For a local symbol lookup use `bash scripts/cppl-context symbol NAME`.
