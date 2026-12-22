# C++L formal semantics reference

What does a proof about a C++ function establish?

The answer depends on the proposition, the state in which each expression
is evaluated and the premises available at that point. This reference
follows all three from a declaration to a verification result.

[SPEC.md](SPEC.md) decides the language semantics. The rule IDs below refer
to that specification. [FOUNDATIONS.md](FOUNDATIONS.md) gives the mathematical
interpretation, [KERNEL.md](KERNEL.md) gives the exact calculus of the current
checker and [STATUS.md](STATUS.md#proof-system-status) records coverage.
The judgments below are mathematical notation, separate from the
[source grammar](GRAMMAR.md).

## Reading a judgment

Fix the C++ standard, target, compilation options and library models. Clang
resolves the ordinary C++ entities, types, conversions and operations under
that configuration. Changing any of these can change the proposition to
prove. For example, the common type after integer promotions and the usual
arithmetic conversions determines whether addition wraps or requires a
signed overflow check.

[Verification contexts](SPEC.md#normative-annex-a--verification-contexts-and-semantic-judgments)
use the following judgment at a particular program point (JUDGMENT-001
through JUDGMENT-007).

```text
Γ ; Σ ; Π ⊢ P
```

| Component | How to read it |
| --- | --- |
| `Γ` | In-scope binders, premises and named evidence. A proof arm can extend this context locally. |
| `Σ` | The current logical state. A read of a place denotes its value at the version reached on this path. |
| `Π` | Conditions established on the route that reached this point. |
| `P` | The obligation here. Generating it supplies no evidence for it. |

[Foundations](FOUNDATIONS.md#7-contexts) singles out the storage and capability
context `Ω` and the explicit trusted premises `Δ`. For example, permission to
read through `p` is a state requirement. A comparison of the access index
with the extent is a value proposition. A trusted premise used by either
remains visible in the dependency record.

Three checks connect a source claim to a program.

| Question | Where it is decided |
| --- | --- |
| Does the evidence establish the exact value proposition under its premises? | The kernel checks a typed proof term. |
| Do the selected objects, permissions, versions and effects justify that proposition at this point? | The [storage and capability checks](MEMORY_MODEL.md) establish the state conditions. |
| Is the claim about the program being built? | Resolution, elaboration into typed verification IR (VIR), obligation generation, implementation binding and [erasure](ERASURE.md) establish correspondence. |

The latter two checks are part of the [trust boundary](TRUST.md#7-source-to-core-correspondence-tcb).
A proof of a correctly typed formula cannot detect a missing path in the
translation that generated it.

## From a Law to evidence

For a Law `L` with parameters `x`, premise `A` and conclusion `B`, the
goal over the declared domains is `∀ x. A(x) → B(x)`. An omitted premise is
true. Applying `L` to arguments denotes the instantiated proposition.
A proof of one instance alone leaves the universal goal open. A semicolon
requests evidence from automation. A written body supplies steps for the same
checker (LAW-001 through LAW-004, PROOF-001 through PROOF-007).

Consider these declarations from the [proofs fixture](../tests/fixtures/equivalence/proofs.cpp).

```cpp
pure unsigned identity(unsigned x) {
    return x;
}

law identity_at_zero(unsigned x)
    expects (x == 0u)
    proves (identity(x) == 0u);

proof identity_at_zero_holds(unsigned x)
    proves (identity_at_zero(x))
{
    assume h : x == 0u;
    rewrite h;
    refl;
}
```

1. Open the universal binder at an arbitrary `unsigned` value `x`. The
   goal is now an implication. `assume` introduces its premise `x == 0u`
   under the name `h`. It can also name an available unnamed premise.
   In any other situation the step fails (PROOF-008 through PROOF-010).
2. The checked equality `h` permits replacing `x` by `0u` in the goal
   (PROOF-011). The resulting goal compares `identity(0u)` with `0u`.
3. Unfolding the checked definition reduces both sides to the same value.
   Reflexivity closes the goal. Discharging the premise and binder yields the
   implication for every `x`, including the values for which the premise is false.

The last two steps use different kinds of equality. **Propositional equality**
has evidence that can be used for substitution. **Definitional equality** is
the checker's conversion judgment under its allowed reductions. C++ `operator==`
has the meaning of the selected operation. Lifting a side-effect-free Boolean
expression asserts that it evaluates to true. Treating that result as formal
equality requires a justified correspondence (BOOL-001, EQ-001 through EQ-010).

### Reading a proof state

The current goal and the evidence in scope determine the next step. For
example, given evidence for `A → B → G` with goal `G`, `apply` leaves
`A` and `B` as ordered subgoals. `exact` requires evidence for the goal
itself after instantiation and conversion. Arguments must be defined and
any premises required to use a conclusion must be discharged, including
membership of refined arguments (PROOF-006, PROOF-007, PROOF-016).

| Formal goal | Evidence needed for introduction |
| --- | --- |
| `P ∧ Q` | Evidence for both components. |
| `P ∨ Q` | Evidence for the selected alternative and its injection into the disjunction. |
| `P → Q` | A derivation of `Q` in a scope extended by a premise `P`. |
| `∀ x : T. P(x)` | A derivation for a fresh arbitrary `x` in the domain of `T`. |
| `∃ x : T. P(x)` | A witness of type `T` and evidence of `P` at that witness. |

These are formal connectives when the specification grammar selects them
(BOOL-002). Ordinary C++ subexpressions within them retain their own
definedness conditions. The [kernel reference](KERNEL.md#10-evidence-and-the-checking-judgment)
describes the evidence the checker actually consumes.

### Scope and definedness

- A quantified variable ranges over its modeled type. Opening an existential
  for elimination keeps the fresh witness local. Substitution preserves
  binding under nested quantifiers (FORALL-001, EXISTS-004, EXISTS-005).
- A local `let` needs evidence before its name enters scope. A case premise
  holds only in its arm. Each alternative needs a branch or checked evidence
  of impossibility. Failing to find a way to reach a branch gives no proof
  of contradiction (PROOF-012 through PROOF-015, VERIFIED-023, CASE-018).
- Induction on `@N` needs a base case at zero and a successor step using
  the predecessor hypothesis. For an unsigned machine type `T`, the step
  also receives `pred < max(T)`. This excludes wraparound. Signed integers
  and pointers have no such induction principle (INDUCT-001 through INDUCT-005).
- Unfolding a standalone `pure` definition requires checked totality on
  its domain and absence of observable effects. A `verified pure` call with a
  precondition owes that precondition where the application is selected.
  Unfolding cannot bypass it (PURE-001, PURE-008, ARITH-010, ARITH-011).
- For `P && Q` or `P ==> Q`, check the operations in `P` first and those in
  `Q` where `P` holds. For `P || Q`, check `Q` where `P` fails. Equivalence
  requires both sides to be defined. Every operand must be well-formed and
  side-effect-free (SPECEXPR-007, SPECEXPR-008).
- Machine values retain their conversions, widths and signedness. For example,
  `x + 1u > x` fails at the maximum `unsigned` value. For `int x`, evaluating
  `x + 1` at the maximum instead violates definedness. Proof-side `@N` and
  `@Z` have their own domains. Floating operations retain the modeled format,
  rounding and exceptional values (ARITH-001 through ARITH-005, FLOAT-001
  through FLOAT-004,
  [machine arithmetic coverage](STATUS.md#machine-arithmetic-status)).

## From a body to obligations

For an entry state `s₀`, a normal post-state `s₁` and a returned value `r`,
read the normal-return part of a contract as follows.

```text
Valid(parameters, s₀) ∧ expects(s₀) ∧ NormalReturn(body, s₀, r, s₁)
    ⇒ ensures(s₀, r, s₁)
```

The formula describes partial correctness. In addition, each evaluated
operation owes its definedness and access conditions **before** it executes,
even on a path that never returns. A verified caller establishes parameter
validity and `expects` at entry. An ordinary native caller can pass a value
outside that domain. The contract supplies no guarantee for that invocation
(CONTRACT-001, CONTRACT-002, CONTRACT-006, REFINE-026, UB-001 through UB-004).

Here `Valid` includes the predicates of any refined bases and the validity
of live refinement-bearing subobjects. For an indexed refinement, substitute
the actual index into its predicate. For example, entering `Index<4u>` for
`type Index(unsigned n) = unsigned where (self < n);` requires a value below
four (REFINE-015, REFINE-028 through REFINE-033). A function-level
`invariant (I)` adds `I` to both boundary predicates, evaluated in the
respective states. It imposes no condition at intervening points or on
exceptional exit (CONTRACT-016).

| Program point | Obligation and change of context |
| --- | --- |
| Read or write | Resolve the current version. A write owes validity of the converted value, including any refinement, and updates all affected observations (REFINE-010, VERIFIED-025 through VERIFIED-030). |
| Condition | Follow C++ evaluation order. On each successor add only the outcomes evaluated there. Preserve all permitted orders when C++ leaves a choice (EXPR-002, VERIFIED-019 through VERIFIED-024). |
| Verified call | Resolve the entity, instantiate and establish its entry requirements, then apply its checked effects. On normal return use its postcondition at a fresh result and the resulting storage versions (VERIFIED-011 through VERIFIED-018, VERIFIED-032). |
| Normal return | Check result validity, `ensures` and any function invariant on this path. Value parameters denote entry values, reference and pointee observations use the post-state, and `old(e)` reads the entry state. A `void` return has no `result` (CONTRACT-017, VERIFIED-009, VERIFIED-010, VERIFIED-031). |
| Throw or unwinding | Follow the exceptional successor, including required destruction. A bypassed normal postcondition supplies no facts. An exception escaping a `noexcept` function causes termination (JUDGMENT-007, EXCEPT-001, EXCEPT-002). |

For instance, a false built-in `A && B` reaches the continuation either
through `¬A` or through `A ∧ ¬B`. Only the second route evaluated `B`.
A true `A || B` similarly admits `A` or `¬A ∧ B`. A later use of a saved
condition must respect both the route and the versions it tested.

### Worked call

The [verified paths fixture](../tests/fixtures/verified_paths.cpp) contains
these two functions.

```cpp
verified unsigned bounded(unsigned x)
    expects (x <= 10u)
    ensures (result <= 10u)
{
    return x;
}

verified unsigned guarded_call(unsigned x)
    ensures (result <= 10u)
{
    if (x <= 10u) {
        return bounded(x);
    } else {
        return bounded(10u);
    }
}
```

In `bounded`, substituting the returned `x` gives `x ≤ 10 → x ≤ 10`.
Once that contract is checked, each path in `guarded_call` can use it.
For a path condition `C`, a call `bounded(a)` and the caller's remaining
goal `Q`, the value obligations have this shape.

```text
C ⇒ a ≤ 10
C ⇒ ∀ r : unsigned. (r ≤ 10 ⇒ Q(r))
```

The second obligation covers every result allowed by the contract. The
caller cannot choose a convenient one. Here `Q(r)` is `r ≤ 10`.

| Route | Before the call | After normal return |
| --- | --- | --- |
| `x ≤ 10` | Prove `x ≤ 10` from the guard. | The callee gives `r ≤ 10`, which closes the caller's goal. |
| `x > 10` | Prove `10 ≤ 10` for the literal argument. | The same postcondition closes the goal for this path's `r`. |

Replacing the second argument with `x` would require `x > 10 → x ≤ 10`.
Using the callee's postcondition to justify that call would be circular.
The [negative path tests](../tests/negative/verified_paths.sh) also check
incorrect branch polarity and conclusions stronger than the guard.

### Loops and recursion

A loop invariant is proved on entry and re-established on every edge back
to the head. Model each place the loop can change with a fresh head version.
A condition-controlled exit supplies the invariant and the false guard at
the relevant test. A `break` has its own exit facts. A `continue` follows the
loop's remaining step and test as C++ specifies. Returns and exceptions have
their own obligations (LOOP-002 through LOOP-009).

A normal-return contract alone permits divergence. A `decreases` clause adds
a separate claim. Each applicable back edge or recursive call owes defined
measures and strict lexicographic descent in a well-founded order. Computation
used to produce proofs or normalize terms must itself terminate
(TERMINATION-001 through TERMINATION-008). A proof of total correctness
also accounts for termination of the calls on which the function depends.
A caller can use a partial contract on normal return while its own
termination remains open (CORRECT-001 through CORRECT-006).

## Reading the result

For a logical goal `G` depending on trusted propositions `Q₁ … Qₙ`, the
[acceptance check](KERNEL.md#1-the-boundary) compares the kernel's accepted
proposition with `Q₁ → … → Qₙ → G`. The report retains the premises.
An imported result also depends on the checked identity of the entity and
its implementation. See [binding evidence](TRUST.md#312-binding-evidence-to-the-implementation).

| Status | What the status attaches to |
| --- | --- |
| `PROVEN` | A proposition with accepted evidence under the reported premises. |
| `TRUSTED` | An explicit assumption. Using it in a derivation leaves it in the dependency record. |
| `RUNTIME-CHECKED` | A property established at an explicit validation site for the tested value. |
| `UNSAFE` | An explicit execution boundary. Its effects can invalidate facts and supply no proof evidence. |
| `UNVERIFIED` | Code or a property for which no verification claim has been established. |
| `UNRESOLVED` | An outstanding obligation. A required one prevents acceptance. |

For a concrete distinction, [`percentage_or_zero` and `validated_percentage`](../tests/fixtures/runtime_validation.cpp)
establish the same range on return. The first proves membership from the
ordinary branch condition. The second explicitly evaluates
`validate<Percentage>(raw)`. Its successful test is `RUNTIME-CHECKED`.
The contract can still be `PROVEN`, with that site recorded transitively
where the contract is used. The [erasure reference](ERASURE.md#explicit-validation)
shows what runs in each case.

Timeout, unsupported semantics and rejected evidence cannot supply a missing
premise. The rules governing these distinctions are STATUS-001, STATUS-002,
STATUSPROMO-001, STATUSPROMO-002, RUNTIMECHECK-010 through RUNTIMECHECK-015
and FUNDAMENTAL-001. See [current limits](STATUS.md#what-cl-does-not-currently-claim)
for the scope of executable claims.
