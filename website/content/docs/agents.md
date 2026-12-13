# Working with AI and automation

C++L is designed for both human developers and AI coding agents. The same rules of proof apply to both: a confident answer is not checked evidence.

## A practical workflow

1. Write the intended property as a contract or Law.
2. Ask the coding assistant to implement the behavior without weakening that property.
3. Compile and verify the result, inspect failed obligations and review the trust report.
4. Keep independent tests for behavior that was not specified or verified.

Do not ask an agent to make a proof pass by adding unjustified trusted laws, dropping preconditions, or silently marking an operation unsafe. A successful compilation is only useful when it preserves the intended guarantee.

## Working on the C++L compiler itself

Automated tools contributing to the compiler must follow the repository's mandatory `AGENTS.md` rules and the relevant project skills. Those are engineering instructions, not a language tutorial. The complete rules live in GitHub and remain authoritative; this overview does not replace them.

If you are writing applications in C++L rather than modifying the compiler, start with the [developer guide](/docs/developer_guide/) and [language handbook](/docs/language/). For the compiler contribution workflow, see [Contributing](/docs/contributing/).
