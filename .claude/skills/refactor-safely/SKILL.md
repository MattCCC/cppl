---
name: refactor-safely
description: Review the dependencies of a proposed C++L refactor.
---

Follow [AGENTS.md](../../../AGENTS.md) and the applicable maintainer skills.
Use [minimal graph output](../../../CLAUDE.md#optional-graph-navigation)
when available.

Check `get_impact_radius` and preview renames before editing. Identify
consumers, tests and mutation anchors. Compare `get_affected_flows` with
`bash scripts/cppl-context changed --tests` and the actual diff. Check that
semantics, provenance and diagnostics are preserved.
