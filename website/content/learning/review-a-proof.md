## Read the proposition before the verdict

A mechanically accepted proof establishes the proposition it states, not every desirable behavior. A postcondition of `result >= 0` does not specify the correct price. An impossible precondition can make a conditional property unhelpful to real callers. Review whether the stated obligation matches the application requirement.

## Inspect the evidence boundary

The report’s trust closure matters as much as the word PROVEN. Look for trusted laws, unsafe regions, library models, imported contracts, runtime validations and toolchain assumptions. A proof relative to a false trusted premise is not evidence that the program is correct in the real world.

## Review normal return and termination

A normal-return contract does not by itself establish that the function returns, nor does it fully describe exceptions. A termination measure must decrease on each modeled continuing iteration or recursive step. The partial-correctness lesson contains a deliberately nonterminating route that illustrates this distinction.

## Check the runtime contract

Proof-only declarations erase. A runtime validation stays. Review whether erasure preserves the required behavior and whether an ordinary caller could violate a premise. Keep tests for integration, requirements that were never formalized, and the unverified environment.

## Done when

You can write a short review stating the verified proposition, its premises, the evidence status, the remaining trust boundary and the tests that still matter. The [trust guide](/guides/trust-boundaries/) provides more context.
