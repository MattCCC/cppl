# What CPPL can do today

CPPL and its C++ language extension, C++L, are ready for evaluation and for adding proofs alongside existing tests and reviews. It is not yet a replacement for every other assurance technique in production or safety-critical software.

## What you can explore

The 1.2.0 development documentation describes the V1 verified subset and subsequent extensions. The following are useful starting points, not a claim that every variation is supported:

| Area | Start here |
| --- | --- |
| Function contracts and verified calls | [verified](/docs/language/verified/) |
| Laws, written proofs and intermediate facts | [proof](/docs/language/proof/), [let](/docs/language/let/) |
| Loop reasoning and termination | [invariant](/docs/language/invariant/), [decreases](/docs/language/decreases/) |
| Refinements and input validation | [type](/docs/language/type/), [validate](/docs/language/validate/) |
| Machine arithmetic | [language handbook](/docs/language/) |
| Memory validity and trust | [language handbook](/docs/language/), [trust model](/docs/trust/) |

## What a successful proof means

`PROVEN` means checked evidence establishes a specific claim relative to its trust closure. That includes the checker, the C++-to-proof translation, relevant toolchain behavior and any listed dependencies. Trusted premises, explicit runtime validations and unsafe operations have different meanings; they are not silently upgraded to unconditional proofs.

If a proof cannot be established, the required verification fails. That alone does not establish that the program is wrong.

## What is not ready yet?

Do not infer universal C++ verification, complete memory safety, verified concurrency or support for every platform. The 1.2.0 changelog describes memory-safety profile work, but explicitly distinguishes policy and reporting infrastructure from actual resource-checker coverage. Review the current implementation matrix and its precise status rows before using a profile.

Kernel review, wider proof testing and the trusted C++-to-proof translation remain important boundaries. Keep ordinary tests, security reviews and appropriate runtime checks.

[Read the roadmap](/docs/roadmap/) or [check the published releases](https://github.com/MattCCC/cppl/releases). The original status document linked below remains authoritative for exact coverage at the imported revision.
