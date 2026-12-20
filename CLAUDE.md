# Claude Code Instructions

Read and follow `AGENTS.md` before modifying this repository.

`AGENTS.md` is the canonical repository policy and overrides this file if they differ.

For task-specific workflows, inspect `.agents/skills/` and read the relevant `SKILL.md` files before making changes.

Do not duplicate repository rules in this file.

## Optional graph navigation

For the four navigation shortcuts in `.claude/skills/`, use
`get_minimal_context` to narrow a broad question. For a known symbol or file,
go directly to the relevant graph query. Start with `detail_level="minimal"`
and a small result limit. Expand only ambiguous or incomplete results.
Follow the [tool routing rules](AGENTS.md#tool-routing) for freshness checks,
working-tree verification and fallbacks.
