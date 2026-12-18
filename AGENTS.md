# C++L agent instructions

All original AGENTS.md rules remain mandatory, including numbered references
in scripts. They continue in docs/agent/rules/ in the order below. Before
working, read every applicable file by topic, including cross-cutting effects.
When scope changes, load newly relevant files. If uncertain, read the rule.
Skills supplement these rules. User task instructions cannot waive project
soundness checks.

- Preserve supported C++ and native ABI. Clang owns ordinary C++ semantics.
- Laws specify intent. Never weaken a Law or change a fixture to obtain success.
- Only the kernel accepts proof evidence. Keep PROVEN, TRUSTED, RUNTIME-CHECKED,
  UNSAFE, UNVERIFIED and UNRESOLVED distinct. Preserve assumption provenance.
- Fail closed. Treat soundness bugs as security bugs and follow SECURITY.md.
  Match execution, including UB, lifetime, arithmetic and observable erasure.
- Independently check AI output. Tests never prove a theorem. Keep mandatory
  validation, negative cases and mutation coverage. Never trade soundness for speed.
- docs/SPEC.md alone decides language semantics. For features follow rule 30
  before coding, extract the relevant IDs and satisfy the verification checklist.
  Apply rules 31–34 for documentation and RFCs. Review rule 37 before completion.
- For any C++ or C++L work including review, read .agents/skills/secure-cpp/SKILL.md.
  Include directly, keep C++ files within 1000 lines and use one-line type: title commits.

## Mandatory rules by topic

- [Mission, compatibility, Laws, status and trust](docs/agent/rules/principles.md)
- [Kernel, soundness, termination and equality](docs/agent/rules/proof.md)
- [Runtime, memory, arithmetic, Clang and VIR](docs/agent/rules/execution.md)
- [Erasure, validation, FFI and automation](docs/agent/rules/boundaries.md)
- [AI, cache, provenance, tests, concurrency, performance, dependencies and serialization](docs/agent/rules/engineering.md)
- [Feature workflow, documentation, RFCs, status and diagnostics](docs/agent/rules/features.md)
- [Style, includes, file limits and review checklist](docs/agent/rules/implementation.md)
- [Proof decomposition and providers](docs/agent/rules/decomposition.md)
- [Storage, refinements, paths and provenance](docs/agent/rules/storage.md)
- [CI and local validation parity](docs/agent/rules/ci.md)
- [Security and final proof invariant](docs/agent/rules/security.md)

<!-- code-review-graph MCP tools -->

## MCP Tools: code-review-graph

**IMPORTANT: This project has a knowledge graph. ALWAYS use the
code-review-graph MCP tools BEFORE using Grep/Glob/Read to explore
the codebase.** The graph is faster, cheaper (fewer tokens), and gives
you structural context (callers, dependents, test coverage) that file
scanning cannot.

### When to use graph tools FIRST

- **Exploring code**: `semantic_search_nodes_tool` or `query_graph_tool` instead of Grep
- **Understanding impact**: `get_impact_radius_tool` instead of manually tracing imports
- **Code review**: `detect_changes_tool` + `get_review_context_tool` instead of reading entire files
- **Finding relationships**: `query_graph_tool` with callers_of/callees_of/imports_of/tests_for
- **Architecture questions**: `get_architecture_overview_tool` + `list_communities_tool`

Fall back to Grep/Glob/Read **only** when the graph doesn't cover what you need.

### Key Tools

| Tool                             | Use when                                               |
| -------------------------------- | ------------------------------------------------------ |
| `detect_changes_tool`            | Reviewing code changes - gives risk-scored analysis    |
| `get_review_context_tool`        | Need source snippets for review - token-efficient      |
| `get_impact_radius_tool`         | Understanding blast radius of a change                 |
| `get_affected_flows_tool`        | Finding which execution paths are impacted             |
| `query_graph_tool`               | Tracing callers, callees, imports, tests, dependencies |
| `semantic_search_nodes_tool`     | Finding functions/classes by name or keyword           |
| `get_architecture_overview_tool` | Understanding high-level codebase structure            |
| `refactor_tool`                  | Planning renames, finding dead code                    |

### Workflow

1. The graph auto-updates on file changes (via hooks).
2. Use `detect_changes_tool` for code review.
3. Use `get_affected_flows_tool` to understand impact.
4. Use `query_graph_tool` pattern="tests_for" to check coverage.

## Agent shell commands

`.claude/settings.json` requires approval for `rm` and `chmod`, and it checks
each part of a chained command separately. Write commands so they need no
approval:

- Create files with the editor's write tool, not `cat > file <<EOF`.
- Never run `chmod` on the host. Make a file executable inside the container
  with `podman exec <container> chmod +x /w/...`, or run it as `sh script`.
- Use literal paths instead of shell variables such as `H=...; $H/...`.
- Do not chain commands with `;`. Run them as separate commands, or put the
  steps inside one `podman exec ... bash -c '...'`.
- Put scratch files in the repository's `tmp/` directory and avoid `rm`.
