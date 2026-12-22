# cppl-mcp

`cppl-mcp` offers the [CPPL](../../README.md) compiler for **C++L - C++ with Laws**
to a coding agent as tools
of the [Model Context Protocol](https://modelcontextprotocol.io): the agent can
verify a source, read why an obligation is open and look at what a proof rests on,
without a shell. It is installed beside the compiler, except on Windows.

---

## Setting it up

Use a trusted local checkout and a matching documentation revision. Choose
the narrowest workspace that contains the selected sources. The client controls
which requests to issue. Tool responses carry the compiler's verdicts and
assumptions and confer no additional proof authority.

An MCP client starts the server and talks to it over standard input and output. Most
clients take a configuration like this one:

```json
{
  "mcpServers": {
    "cppl": {
      "command": "cppl-mcp",
      "args": ["--workspace=/absolute/path/to/project", "--docs=/absolute/path/to/cppl/docs"]
    }
  }
}
```

`--workspace` is required and names the only directory whose sources are compiled.
`--docs` names the `docs/` directory of a CPPL source tree; without it the last two
tools below are not offered. `--cppl=<path>` names the compiler when it is not the
`cppl` on `PATH`.

The server speaks protocol revisions 2025-11-25 and 2025-06-18.

## Tools

| Tool | Arguments | What it answers |
| --- | --- | --- |
| `cppl_version` | | the compiler's identity |
| `cppl_check` | `path`, `standard` | whether the source verifies |
| `cppl_prove` | `path`, `standard` | how each obligation ended |
| `cppl_explain` | `path`, `standard`, `obligation` | the goal, hypotheses and counterexample of each unresolved obligation, or of one |
| `cppl_trust_report` | `path`, `standard` | the trust report of the compile, or its summary when it is long |
| `cppl_lint` | `path`, `standard` | the source's findings, as `cppl-dev lint --format=json` writes them |
| `cppl_format` | `path` | the file as `cppl-format` writes it |
| `cppl_capabilities` | | the start of `STATUS.md` |
| `cppl_search_docs` | `query`, `document` | the lines of the documents that contain a text |

`path` is relative to the workspace, and `standard` is `c++17`, `c++20` (the default),
`c++23` or `c++26`. A tool that fails, and a compile that refuses the source, answers with
`isError` set and the diagnostics.

A source is compiled alone, with no other option. A project that needs include
paths, macros or verification interfaces has to be checked by its own build.

`cppl_lint` lints one source as `cppl-dev lint` does
([Linting](../cppl-dev/README.md#linting)) and answers with its `cppl-lint` document
under `lint`, with `isError` set when the lint fails: an error finding, or warnings
past the budget. The workspace's `cppl-lint.json`, when there is one, sets levels, the
warning budget and suppressions; one that cannot be looked at, is not a file of the
workspace, or that the linter refuses, fails the call. One source is not the project:
the rules judged only over the whole project, a Law or proof nothing uses and a
suppression that matches nothing, are not reported, and the answer lists them under
`not_checked`. `cppl-dev lint` over the project reports them. A document longer than a
reply carries keeps its first findings and counts the rest in `findings_left_out`; one
whose summary alone is longer fails the call.

## What it can and cannot do

No tool changes the workspace, links or runs a program, takes a compiler option or
reaches the network. A path that leaves the workspace, by `..` or by a symbolic link,
is refused. Messages, files, output and the time of a compile are bounded, and one
request is served at a time.

This is no sandbox. The compiler reads every file a source includes, inside the
workspace or not, and the agent sees the diagnostics, which its client may send to a
model. Use it with workspaces you trust. A verdict is the compiler's; the server
decides nothing.
