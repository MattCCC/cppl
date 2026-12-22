---
name: review-changes
description: Review a CPPL diff against the affected rules and tests.
---

Follow [AGENTS.md](../../../AGENTS.md) and the applicable maintainer skills.
Use [minimal graph output](../../../CLAUDE.md#optional-graph-navigation)
when available.

Use `bash scripts/cppl-context changed --review`. Compare graph
`detect_changes` and `get_affected_flows` results with the diff. Query
`tests_for` for changed decisions and inspect negative coverage. Report
findings by severity with file locations, evidence and untested cases.
