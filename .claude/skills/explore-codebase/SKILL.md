---
name: explore-codebase
description: Locate the CPPL component and tests responsible for a feature.
---

Follow [AGENTS.md](../../../AGENTS.md) and the applicable maintainer skills.
Use [minimal graph output](../../../CLAUDE.md#optional-graph-navigation)
when available.

Start feature work with `bash scripts/cppl-context feature NAME`. Use
`file_summary` on the implementation entry point and `callers_of` to find
consumers. Check the implementation map and test matrix for the relevant
rules and verify the current call path.
