# Contribute to C++L

You can help improve C++L without being an expert in type theory. Clear examples, reproducible bugs, better diagnostics and accurate documentation are valuable contributions.

## Pick a starting point

- Try a [language handbook](/docs/language/) example and suggest a clearer explanation.
- Report a verifier problem with the smallest program that reproduces it.
- Improve a test, editor integration or developer-facing guide.
- Discuss a new language feature through an RFC before changing its semantics.

Start with [GitHub Issues](https://github.com/MattCCC/cppl/issues) and the [RFC archive](/rfcs/). Report suspected soundness or security issues privately instead.

## A typical contribution

1. Read the relevant specification and implementation status, then choose a focused change.
2. Create a branch, reproduce the problem and add a test that demonstrates it.
3. Make the smallest change consistent with the language semantics.
4. Add both accepted and refused cases when changing verification behavior.
5. Run the [local checks](/docs/ci/) and submit a pull request explaining the change and its limits.

For language changes, update the authoritative specification, grammar and relevant trust or foundations documents. The website explains those documents; it does not redefine the language.

## Why the bar is high

A false theorem can undermine every proof that depends on it. Kernel changes require particularly careful reasoning, negative and malformed-input tests, and an explanation of their soundness impact. Do not relax verification, add hidden assumptions or weaken tests just to make a change pass.

Read the original contribution policy and repository rules before working on the compiler. See [Community conduct](/docs/code_of_conduct/) for how we work together.
