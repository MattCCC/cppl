## Read the first meaningful diagnostic

Do not start by weakening the contract. Preserve the source, compiler version, flags and failing obligation. A refusal may originate in the parser, C++ semantics, a proof obligation, an unsupported model or a trust policy. A later diagnostic may be a consequence of an earlier one.

| Symptom | First question |
| --- | --- |
| Counterexample | Is the proposed property actually true for that input? |
| Missing evidence | Which premise or intermediate proposition is needed? |
| Unsupported construct | Is it in the current verified subset? |
| Undefined operation | Can every modeled execution reach the operation safely? |
| Trust dependency | Does this proof rely on an explicit assumption? |

## Reduce the reproducer

Keep the original contract and reduce the body to the smallest case that still fails. Record the signedness and widths of the operands. For a loop, separate initialization, preservation and the exit condition. For calls, examine the callee’s precondition and what its postcondition actually promises.

## Repair the actual cause

If a subtraction can underflow, guard the input or state the correct requirement; if a loop loses its invariant, fix the update or choose a stronger inductive invariant. If a valid claim is unsupported, isolate it outside the verified region with an explicit boundary and review that boundary. Do not mark the missing proof as trusted merely to get a green build.

## Keep a negative test

Save a minimal version that must be refused and a corrected counterpart that should verify. The project's [contribution guide](/docs/contributing/) explains why both matter. The browser playground exposes selected bad variants for learning, but it does not produce actual compiler diagnostics.

## Done when

A colleague can reproduce the original failure, explain why the repair is appropriate, and identify any remaining trust assumptions.
