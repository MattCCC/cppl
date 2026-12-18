# 30. Finding the rules that apply

`docs/SPEC.md` is the single canonical specification. It is not split, and
nothing summarizes away its authority.

Do not read it end to end to implement a feature. Normative statements carry
stable `[FAMILY-NNN]` anchors, and `docs/agent/` indexes them:

```text
docs/agent/FEATURE_INDEX.md           feature -> rules and documents
docs/agent/IMPLEMENTATION_MAP.md      rules -> components and required behavior
docs/agent/INVARIANTS.md              what holds for every feature
docs/agent/TEST_MATRIX.md             rules -> required tests
docs/agent/VERIFICATION_CHECKLIST.md  the completion contract
docs/agent/features/*.yaml            machine-readable manifests
```

Before implementing a feature:

```text
1. locate the feature in docs/agent/FEATURE_INDEX.md
2. extract its rules:
       cppl-spec-rules extract --feature <name>
3. read docs/agent/INVARIANTS.md
4. read the feature's entry in docs/agent/IMPLEMENTATION_MAP.md
5. inspect existing implementation and tests
6. implement the complete rule set, not the motivating example
7. add positive, negative, interaction, adversarial and erasure tests
8. satisfy docs/agent/VERIFICATION_CHECKLIST.md
9. update docs/STATUS.md only after the implementation passes
```

Cite rule IDs, not section numbers. Section and line numbers move; rule IDs do
not.

```cpp
// SPEC: REFINE-010
TEST(RefinementWrite, RejectsUnprovenReplacement) { ... }
```

A feature is not complete because its syntax parses. Recognizing `decreases` is
not termination checking. The completion contract in
`docs/agent/VERIFICATION_CHECKLIST.md` defines DONE.

`docs/STATUS.md` records what is implemented. It MUST NOT be used to weaken a
requirement in `docs/SPEC.md`.

---

# 31. Documentation ownership

Use each document for one purpose:

```text
README.md
    mission and overview

docs/SPEC.md
    normative language semantics

docs/GRAMMAR.md
    normative concrete grammar referenced by docs/SPEC.md

FOUNDATIONS.md
    mathematical foundations

docs/KERNEL.md
    the exact core calculus the kernel implements, per core version

docs/DESIGN.md
    design rationale

ARCHITECTURE.md
    implementation components and data flow

TRUST.md
    TCB and trust boundaries

COMPATIBILITY.md
    C++ / ABI / ecosystem compatibility

ROADMAP.md
    implementation sequence

STATUS.md
    implementation maturity

docs/DEVELOPER_GUIDE.md
    how to work in the language and extend the compiler

docs/QUICKSTART.md
    a first proof, from an installed compiler

docs/COOKBOOK.md
    where the developer guide shows each common task

docs/FAQ.md
    short answers, each naming the document that decides

docs/TROUBLESHOOTING.md
    what to do about a problem, by symptom

docs/MUTATION_TESTING.md
    mutation-testing policy: entries, outcomes, equivalent mutants

tools/<tool>/README.md
    how to build, run and test one tool, and its own non-goals

SECURITY.md
    soundness/security policy

ACKNOWLEDGEMENTS.md
    intellectual and project credit

docs/agent/
    agent execution layer: indexes docs/SPEC.md, never overrides it

docs/rfcs/
    substantial language changes
```

Do not duplicate normative semantics unnecessarily.

Reference the authoritative document.

---

# 32. Mandatory documentation updates

Update `docs/SPEC.md` when changing:

- language meaning
- proof rules
- type rules
- equality
- normalization
- termination
- contracts
- unsafe semantics
- erasure semantics

Update `TRUST.md` when changing:

- TCB size
- solver trust
- FFI trust
- backend trust
- kernel trust
- erasure trust
- trusted assumptions
- cache trust

Update `docs/ARCHITECTURE.md` when changing:

- compiler stages
- component boundaries
- major data flows
- IR boundaries
- solver architecture
- cache architecture
- frontend/backend relationships

Update `STATUS.md` when implementation maturity changes.

Update `docs/agent/` when adding a feature or a normative rule:

- assign IDs to new normative statements: `cppl-spec-rules assign`
- add or update the feature in `docs/agent/FEATURE_INDEX.md`
- add or update `docs/agent/features/<name>.yaml`
- add its components to `docs/agent/IMPLEMENTATION_MAP.md`
- add its required cases to `docs/agent/TEST_MATRIX.md`

`cppl-spec-rules check` must pass: no duplicate IDs, no citations to rules that
do not exist.

---

# 33. RFC requirement

Use an RFC for substantial changes involving:

- syntax
- proof rules
- core calculus
- type system
- equality
- normalization
- termination
- memory model
- unsafe model
- trusted model
- erasure
- ABI
- concurrency

Do not introduce foundational semantics in incidental implementation patches.

---

# 34. Status promotion rules

Do not mark a feature `IMPLEMENTED` because:

- one example works
- one test passes
- Clang accepts output
- an AI generated working code
- a solver returned success

Promote status only according to `STATUS.md`.

In particular:

```text
IMPLEMENTED != VERIFIED
```

and:

```text
tests pass != proof of soundness
```

---

# 35. Diagnostics invariant

Verification failures should explain:

```text
goal
context
known facts
source location
failed obligation
relevant assumptions
counterexample when available
```

Avoid:

```text
verification failed
```

when useful structured information exists.

Diagnostics must preserve proof/trust provenance.

---

