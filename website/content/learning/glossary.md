## Specification and evidence

**Contract.** A property of a function's entry or normal-return state. In C++L, `expects` and `ensures` express the two sides. See [verified functions](/docs/language/verified/).

**Proposition.** A statement that can be the subject of formal evidence, such as an equality or a conditional property.

**Law.** A named proposition, possibly with parameters and premises. It is not a unit test. See [law and proves](/docs/language/law/).

**Proof obligation.** Something the verifier must establish before it may make a particular claim. For example, an array access may owe a valid-index fact, and a call may owe its precondition.

**Evidence.** A proof object or checked argument establishing an obligation under the available context. Automation can propose evidence; an accepting kernel checks it.

**Counterexample.** A value or execution that violates a property. A single valid counterexample refutes a universal claim; failure to find one does not prove the claim.

**Proof kernel.** The checker at the core of evidence acceptance. The kernel is part of the trust boundary; an abstract proof of a formal model does not automatically verify its C++ implementation. See [the kernel reference](/docs/kernel/).

## Runtime and state

**Erasure.** Removal of proof-only information before ordinary native compilation. Explicit runtime validations and ordinary C++ operations remain. See [proof erasure](/guides/proof-erasure/).

**Ghost state.** Proof-only data that may record runtime values but must not steer ordinary execution. See [ghost](/docs/language/ghost/).

**Refinement.** A base type together with a logical predicate on its values. The base representation remains; a boundary must establish the predicate. See [refinement types](/docs/language/type/).

**Invariant.** A fact that is established at loop entry and preserved through the loop's continuing iterations. A useful invariant relates the current state to the result you want.

**Termination measure.** A quantity that must strictly descend in a well-founded order. See [decreases](/docs/language/decreases/).

**Partial correctness.** If the computation returns normally, its postcondition holds under its premises. It need not terminate.

**Total correctness.** Correctness with a termination guarantee, relative to the modeled semantics and required assumptions. See [partial and total correctness](/docs/language/partial-correctness/).

## Machine semantics and trust

**Machine integer.** A bounded C++ integer with the width, signedness and arithmetic semantics of its type and target. Mathematical integers in proofs are a separate domain.

**Undefined behavior.** C++ behavior for which the standard imposes no requirements. A sound verification claim must account for relevant definedness obligations in its modeled subset.

**Trust closure.** The assumptions and trusted components on which a claim depends, directly and transitively. See [the trust guide](/guides/trust-boundaries/).

**Trusted law.** An explicitly accepted premise, rather than a proposition with independently checked evidence. A claim derived from it is conditional on its truth.

**Unsafe boundary.** A marked region of ordinary runtime behavior for which verification does not establish the stronger guarantee.

**Runtime validation.** A check performed by the executable that establishes a particular fact on its successful path. It is not a proof for every possible input.

**Verified subset.** The part of C++ and C++L whose semantics the current verifier models. Being valid ordinary C++ does not imply being part of this subset. See [implementation status](/docs/status/) and the [formal specification](/docs/spec/).
