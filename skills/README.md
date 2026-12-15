# C++L Agent Skills

Reusable skills for writing **applications and libraries in C++L**, not for
changing the C++L compiler. They follow the [Agent Skills format](https://agentskills.io/specification)
and are written for both humans and coding agents.

## Choose a skill

| Skill | When to use it |
| --- | --- |
| [cppl-write-code](cppl-write-code/SKILL.md) | Implement features and express correct contracts, Laws, refinements and invariants. |
| [cppl-prove-code](cppl-prove-code/SKILL.md) | Diagnose failed obligations, construct evidence and repair code without weakening specifications. |
| [cppl-migrate-code](cppl-migrate-code/SKILL.md) | Adopt C++L incrementally in an existing C++ codebase. |
| [cppl-review-code](cppl-review-code/SKILL.md) | Audit source intent, defined behavior, proof results, trust and coverage. |
| [cppl-build-code](cppl-build-code/SKILL.md) | Integrate the compiler, multi-unit verification, artifacts and CI. |

Use the most relevant skill first; load another only when its workflow is
needed. The repository's `.agents/skills/` are separate workflows for compiler
maintainers. They are not required to use C++L in an application.

## Install in your application project

Choose a C++L release or exact source commit that matches the toolchain you use.
Obtain these directories from that revision (not an unrelated moving branch).
Copy the five complete skill directories, including their supporting files,
into the project's skill discovery location:

| Client | Project-local destination |
| --- | --- |
| Codex | `.agents/skills/` |
| Claude Code | `.claude/skills/` |
| Other Agent Skills clients | The skill directory configured by that client |

For example, from the application root, set `CPPL_SOURCE` to the absolute path
of the selected C++L checkout. Use the appropriate destination for your client.
The following POSIX shell commands refuse to overwrite existing skills:

```sh
DEST=.agents/skills # or .claude/skills
(
    set -eu
    : "${CPPL_SOURCE:?Set CPPL_SOURCE to the C++L checkout path}"
    for name in cppl-write-code cppl-prove-code cppl-migrate-code cppl-review-code cppl-build-code; do
        test -f "$CPPL_SOURCE/skills/$name/SKILL.md"
        if [ -e "$DEST/$name" ] || [ -L "$DEST/$name" ]; then
            printf 'Already exists: %s\n' "$DEST/$name" >&2
            exit 1
        fi
    done
    mkdir -p "$DEST"
    for name in cppl-write-code cppl-prove-code cppl-migrate-code cppl-review-code cppl-build-code; do
        cp -R "$CPPL_SOURCE/skills/$name" "$DEST/$name"
    done
)
```

Keep the matching C++L documentation available locally, or tell the agent which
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
relative to the stated trust closure. C++L's current production-readiness and
platform limitations remain those of the matching `STATUS.md` and `TRUST.md`.

When updating the pack, update affected examples and run the evaluation cases
against the target compiler. Keep skills concise; place detailed material in
references or the existing authoritative documentation. Do not mirror the
entire language specification into prompts.
