# Research and acknowledgements

CPPL builds on decades of work in logic, type theory, formal verification and C++ systems engineering. It does not claim to have invented those foundations.

## Ideas that make CPPL possible

| Idea | Why it matters |
| --- | --- |
| Natural deduction and constructive logic | Give proofs explicit rules rather than relying on confidence. |
| Propositions as types | Connect a proposition with evidence that establishes it. |
| Floyd–Hoare logic and weakest preconditions | Help reason about what a program must establish. |
| Refinement types | Associate a value with a checked property. |
| Automated reasoning | Help discover evidence and discharge obligations. |

The original acknowledgements credit Gentzen, Church, Curry, Howard, de Bruijn, Martin-Löf, Floyd, Hoare, Dijkstra, Coquand, Huet, Freeman, Pfenning and many other researchers and communities. The [mathematical foundations](/docs/foundations/) explain these connections in more detail.

## Related work

Proof assistants and verification languages such as Rocq/Coq, Lean, Agda, Idris, F*, Dafny, VeriFast, RefinedC, Frama-C and others demonstrate different ways to make reasoning about programs precise. C++L applies related ideas to the C++ ecosystem with its own defined semantics and proof-erasure architecture.

Inspiration does not imply affiliation, endorsement or identical guarantees. See the complete upstream acknowledgements for individual credits and project-specific details, and the [research page](/research/) for the industrial MULTOS case study.
