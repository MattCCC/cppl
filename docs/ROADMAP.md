# CPPL Roadmap

This roadmap covers CPPL, the verification platform, and C++L (C++ with Laws), its C++ language extension and currently only supported language.

C++L is intended to become a genuine proof-aware C++ superset, not merely an annotation system around C++.

Verification of programs in other languages through separate frontends is a long-term architectural direction ([ARCHITECTURE.md](ARCHITECTURE.md#platform-and-language-frontends)). It is not part of any release below, and nothing in this roadmap commits to it.

The roadmap therefore prioritizes semantic correctness before language breadth.

This document states the order of work: what each release is for, what belongs to
it and what must hold before it ships. It does not reduce the final language goal,
and it does not state what is implemented. [STATUS.md](STATUS.md) states that, and
keeps three things apart: what is implemented, what is verified mechanically, and
what is planned. A goal or an exit criterion below is never evidence that it is met.

---

# V1 definition

C++L V1 is complete when the language can demonstrate the entire core workflow:

```text
formal Law
    ↓
C++L implementation
    ↓
proof obligations
    ↓
mechanically checked proof
    ↓
proof erasure
    ↓
ordinary C++
    ↓
Clang / LLVM
    ↓
native binary
```

V1 must demonstrate that this workflow is sound enough to build real software against.

V1 shipped as 1.0.0. Its gates are [below](#v1-release-criteria).

---

# Release sequence

| Release | Name |
| --- | --- |
| 1.2.0 | [Production-Ready Mathematical Foundation](#120---production-ready-mathematical-foundation) |
| 1.3.0 | [Memory Safety](#130---memory-safety) |
| 1.4.0 | [Web & JavaScript](#140---web--javascript) |
| 1.5.0 | [Cross-Language Verification](#150---cross-language-verification) |
| 1.6.0 | [Safe Concurrency](#160---safe-concurrency) |
| 1.7.0 | [Verified Standard Library](#170---verified-standard-library) |
| 1.8.0 | [Scalable Verification](#180---scalable-verification) |
| 1.9.0 | [Industrial Hardening](#190---industrial-hardening) |
| 2.0.0 | [Industrial Verified C++](#200---industrial-verified-c) |

A release ships when its exit criteria hold, not on a date. Work that enters a
release early is used as far as its evidence goes, and is never a reason to claim the
release's goal. Every release keeps the criteria of the releases before it: a later
release that breaks one does not ship.

---

# 1.2.0 - Production-Ready Mathematical Foundation

**Goal.** The formal core, its kernel and the path from a Law to a native binary can
be relied on for the admitted subset: the mathematics is complete as specified, the
checker is mechanically verified as far as the milestones below state, and what stays
trusted is named.

**Scope.** The propositions, proof rules, mathematical domains, refinements, contracts,
induction and termination `SPEC.md` specifies, over the subset
[RFC 0022](rfcs/0022-v1-verified-subset.md) and its successors admit. The memory safety
profile is in this release only as far as its reports claim coverage; its full scope is
1.3.0. The explicit checked, wrapping and saturating integer types use
the existing checked builtins and pure definitions within this subset.

[RFC 0049](rfcs/0049-parametric-laws.md) targets universally checked
Laws and on-demand applications. It replaces the driver selectors
proposed by RFCs 0045–0048. Report model and general proof coverage
separately from offline specialization counts.

## Release criteria

A box is ticked on the release candidate, the commit the release would tag, when the
named command, job or document shows it. The mechanics of each command are in
[CI.md](CI.md); the evidence is recorded in [STATUS.md](STATUS.md).

**Production readiness**

- [ ] `make ci-full` passes from a clean tree, and the hosted job `Required CI` of the
  workflow `CI` is green on the same commit.
- [ ] No known case reports `PROVEN` for a claim that is false. Every one found has a
  regression and a mutation entry (`STATUS.md`, "Security status"; `TRUST.md` 36.4).
- [ ] Every refusal a user can meet names its construct and its rule, and every limit is
  stated (`conformance_*` and `negative_*` tests; `KERNEL.md` 14).
- [ ] `README.md`, "Status", and `INSTALL.md`, "What a release claims", state what may be
  relied on and what may not, in agreement with `TRUST.md`.

**Semantic completeness of the core**

- [ ] Every rule of `SPEC.md` 5 to 24 that the core owns is implemented or refused by
  name, and its `STATUS.md` row says which. No row that the release claims is below
  `IMPLEMENTED`.
- [ ] `@N`, `@Z`, `@Seq`, `@Set` and `@Map` with their definedness, finiteness and
  extensional equality; induction over `@N`; measures over `@N`; symbolic refinement
  indices; propositions as loop invariants: each has accepted, refused and adversarial
  tests that pass (`docs/agent/TEST_MATRIX.md` names them; `make test`).
- [ ] The contract semantics of delegating and base construction, of destruction of
  members and bases, and of dispatched calls with effects and measures pass their
  positive and refused fixtures (`SPEC.md` CLASS-019 to CLASS-021; `make test`).
- [ ] `SPEC.md` and `GRAMMAR.md` have no orphan or missing rule
  (`make spec-rules-check`). At release, freeze both documents and verify
  their recorded digests (`ci_frozendocuments`).

**M5, M6 and M7**

The [M5 and M6 implementation record](evidence/m5-m6.md) covers a development
revision. The checks below apply to the release commit.

- [ ] **M5, an executable reference checker** ([KERNEL.md](KERNEL.md) 17): the closure
  record of [CI.md](CI.md#m5-and-m6-exit-evidence) exists for the release commit, with
  no unexplained disagreement between the native and the extracted checker
  (`make ci-formal-full`).
- [ ] **M6, re-checkable evidence** ([KERNEL.md](KERNEL.md) 17): the anchored multi-unit
  bundle is verified independently and the tampered ones are refused
  (`make ci-formal-full`).
- [ ] **M7, native kernel refinement** ([KERNEL.md](KERNEL.md#171-native-execution-refinement-m7),
  [TRUST.md](TRUST.md#55-native-kernel-correspondence-m7)): all four closure conditions
  hold (`make ci-formal`, `make ci-native-kernel`; `STATUS.md`,
  [native kernel refinement](STATUS.md#native-kernel-refinement-m7)):
  1. The checkpoint is stable: all modules and generated certificates compile and are
     audited, and the native host gate and the formal and replay regressions pass.
  2. Source-execution correspondence is complete for every reachable operation,
     including object representation, the standard library, allocation and unwinding,
     native integer and float operations, typing, substitution, normalization, Builder
     and certificate execution, checker control and publication of an Acceptance.
  3. Resource and representation invariants are established from the native execution,
     including the distinction between configurable depth and translation fuel, rather
     than assumed at the public entry point.
  4. The universal native acceptance theorem is composed with the mathematical
     soundness theorem, excludes reachable undefined behavior, and is audited with all
     its dependencies. The verified commit, configuration and remaining external trust
     are recorded.

  `tools/formal/verify_native_obligations.sh --complete` passes on the release commit,
  after `make ci-native-kernel` on the same tree.

  Source identity, passing tests and refinement between models do not close M7.

**Mechanical verification in Rocq**

- [ ] `tools/formal/check.sh` compiles every module of `formal/rocq` with no axiom and no
  admitted proof, and every theorem `Audit.v` and `ReplayAudit.v` name is closed under the
  global context (`make ci-formal`; hosted job `Formal model`).
- [ ] The model states the kernel's own core version and formers
  (`architecture_formal_model`).
- [ ] What is proven and what remains trusted is stated without a gap between the two
  (`TRUST.md` 41). The audit covers the soundness of the calculus, its normalizer,
  arithmetic and replay, models of the surrounding layers, and the certification of a
  unit in the admitted scalar fragment. What remains outside it is M7, the correspondence
  from C++ source to propositions, and erasure (`TRUST.md` 7 to 29).

**Regression and adversarial tests**

- [ ] The whole suite passes under `make test`, `make asan-ubsan` and `make tsan`
  (hosted jobs `Build & test`, the sanitizer job and `ThreadSanitizer`).
- [ ] Every fuzz target passes for its set time and replays its corpus (`make ci-fuzz`;
  hosted job `Fuzzing`).
- [ ] The mutation suite kills every entry or classifies it equivalent under
  `MUTATION_TESTING.md` 5 (`make test-mutations`), with an entry for every check the
  release adds.

**Compatibility, ABI and interoperability**

- [ ] Ordinary C++ keeps its meaning from C++98/03 through Clang 22 C++26
  (`conformance_standard_modes`, `conformance_contextual_identifiers` and
  the source profile in `COMPATIBILITY.md`).
- [ ] A program 1.1.0 verified is verified by 1.2.0, or its refusal is recorded in
  `CHANGELOG.md` with its reason. Interfaces, evidence and caches of another semantics
  are refused, never reinterpreted (`e2e_cross_tu`, `negative_cross_tu`,
  `TRUST.md` TCB-VERSION-002).
- [ ] Erased code and symbols equal those of the handwritten C++ compiled under
  the same options (`e2e_erasure_equivalence`), `-fno-finite-loops` among them where a
  contract is partial because of a loop (`SPEC.md` CORRECT-007), and the ABI statement
  of `COMPATIBILITY.md` holds for the supported target.
- [ ] The acceptance matrix of [RFC 0032](rfcs/0032-clang-language-interoperability.md)
  passes for its initial delivery, or `STATUS.md` names each configuration not shown.

**Performance, diagnostics and delivery**

- [ ] Verification time and memory of the fixture suite and of the validated projects are
  recorded for the release commit next to those of 1.1.0, and no unexplained regression
  remains (`CI.md`, "Release performance evidence (1.2.0)").
- [ ] Each obligation that fails names its source, its goal and what was assumed, and
  internal names do not reach the user (`negative_*` tests; `DEVELOPER_GUIDE.md` 18).
- [ ] The release archive builds reproducibly from the tagged commit, installs, passes its
  tests and is attested (`make release`, `integration_installed_package`, the workflow
  `Release`; `INSTALL.md`).
- [ ] CPPL has been applied to real projects it was not developed on, at least one of them
  built by its own build system. The record in `STATUS.md` names for each what was
  verified, what was refused and why, and every defect found is fixed or listed.

---

# 1.3.0 - Memory Safety

**Goal.** The memory safety profile of
[RFC 0031](rfcs/0031-memory-safety-profile.md) can give its claim for real programs.

**Scope.** The normative scope of RFC 0031: object lifetime, ownership, borrowing,
aliasing, provenance, nullability, bounds, initialization, moves, destruction and dynamic
storage, as obligations checked by the independent resource checker; contracts that state
resources; library summaries and interfaces that carry them; link closure over bound
libraries. The undefined behavior that belongs to memory and casts is owed there. The
lifetime work the class model leaves open belongs here too: dispatched destruction,
polymorphic classes with virtual bases, and memory capabilities in the contract of a
virtual function.

**Exit criteria.**

- Every requirement of RFC 0031 is met or its claim is withheld, as MSP-055 requires.
- The soundness of the resource calculus and of its checking procedure is mechanized, and
  the checker's correspondence to it is tested (MSP-035, MSP-036, MSP-049; `TRUST.md`
  TCB-RES-005).
- Verified memory safety claims correspond to actual C++ object and memory behavior, and
  verified regions cannot silently depend on undefined behavior.

---

# 1.4.0 - Web & JavaScript

**Goal.** Verified C++L code can be used from JavaScript, in the browser and on a server,
with the boundary stated in the trust report.

**Scope.** WebAssembly as a compilation target and Node-API as a native interface, each
under the target-exact semantics `SPEC.md` 29.7 requires and the foreign boundary rules of
`SPEC.md`. What JavaScript hands in is unverified input and enters through runtime
validation.

**Exit criteria.**

- A verified library builds for each admitted target, with the semantics of that target
  and not those of the host.
- Each call across the boundary has an explicit proof or trust status, and refused or
  unvalidated input cannot establish a refinement.
- Erasure and behavior are tested on the target itself.

---

# 1.5.0 - Cross-Language Verification

**Goal.** A contract proven on one side of a language boundary can be used on the other,
with nothing assumed silently.

**Scope.** Contracts and evidence for interfaces to C, Objective-C++ and Swift beyond the
initial delivery of [RFC 0032](rfcs/0032-clang-language-interoperability.md), to the JVM
through JNI, and to operating-system interfaces. Each further language mode needs its own
proposal, as RFC 0032 states.

The [portable VIR tool](../tools/cppl-vir/README.md) supports standalone
verification of scalar models, loop contracts and closed mathematical Laws.
External producers can submit closed kernel goals and link resource
certificates carrying ownership and lifetime effects. Source adapters
can reproduce models and proofs. For supported C17 and C++20 definitions
they can compare the generated object and symbols and reproduce a
single-object Linux shared library. The [standalone SDK](../tools/cppl-vir/sdk/README.md)
supports pinned transitive packages, replayable bundles, a C ABI and
JSON-RPC sessions. Proving arbitrary
frontend translations correct and validating deployment of the final
linked application remain separate tasks.

**Exit criteria.**

- Foreign calls have explicit proof or trust boundaries in every admitted language.
- Evidence that crosses a boundary is bound to the implementation it speaks of, or the
  claim names it as an assumption.

---

# 1.6.0 - Safe Concurrency

**Goal.** Verified code can use threads and atomics without sequential reasoning being
applied where it does not hold.

**Scope.** Threads, atomics, memory ordering, synchronization, race freedom, transfer of
ownership between threads and invariants of shared state, on the memory model of 1.3.0
and the C++ memory model. Until then verified bodies refuse shared mutable state.

**Exit criteria.**

- C++L does not apply unsound sequential reasoning to concurrent C++: each admitted
  operation has a stated ordering and each claim names the interleavings it covers.
- A data race in verified code is refused, and adversarial tests cover each admitted
  pattern.

---

# 1.7.0 - Verified Standard Library

**Goal.** Real applications can use common C++ facilities without dropping immediately
into unverified code.

**Scope.** Models of the rest of the members of `std::array`, `std::span`, `std::vector`
and strings, of element types beyond scalars, iterators and algorithms, of writes to
`std::optional` and `std::variant`, and of smart pointers; verified members of class
templates, which such models need. Trusted summaries are replaced by verified ones
where the source allows it.

**Exit criteria.**

- Every admitted operation has a summary that is verified, or reviewed and named as
  trusted in each report that rests on it.
- The models hold for each supported library implementation, shown by tests against it.

---

# 1.8.0 - Scalable Verification

**Goal.** Keep verification practical for large code bases and expose proof
work to people and external tools in any implementation language.

**Scope.** Incremental verification by semantic dependency, a local
content-addressed proof cache, parallel verification, proof reuse and evidence
transport between units. Consumers independently recheck transported evidence
and certificates from optional external solvers. Versioned, language-independent
interfaces expose machine-readable obligations, proof states, dependency graphs
and diagnostics. External authors, including AI tools, can propose source or
evidence through documented inputs. The compiler leaves authoring decisions
and workflow control to the caller.

**Exit criteria.**

- A change is verified again in proportion to what it affects, with the same verdicts a
  full verification gives.
- Parallel and cached runs agree with full verification. Changed dependencies
  invalidate reuse and missing or invalid evidence cannot establish a claim.
- An external client can inspect a goal, its context and dependencies, submit
  a candidate and recover the verdict and trust closure. Invalid candidates
  fail the same checks as hand-written inputs.
- No solver, cache, AI author or other tool enters the trust base. Each claim
  still rests on independently checked evidence.
- Time and memory on large projects are measured and bounded by a gate.

---

# 1.9.0 - Industrial Hardening

**Goal.** CPPL can be operated by organizations with their own assurance and support
requirements.

**Scope.** More platforms, compilers and library implementations, each tested as the first
one is; authenticated interfaces and evidence; long-term compatibility and deprecation
policy; qualification material for the checker and the toolchain; independent review of the
trusted components; maintenance of the editor and build integrations.

**Exit criteria.**

- Toolchain qualification material identifies the tested configurations, evidence,
  known limits and residual trust. Certification of a particular application
  requires its own requirements, evidence and independent assessment.
- Each supported platform passes the release gates on itself.
- An independent review of the trusted computing base is complete and its findings are
  closed or published.
- Upgrades between releases are tested, including the refusal of outdated artifacts.

---

# 2.0.0 - Industrial Verified C++

**Goal.** Industrial C++ software can be developed and maintained with C++L, with claims
a third party can check.

**Scope.** The work of the releases before it, composed: the sequential and the concurrent
language, the library, foreign boundaries and the toolchain under one assurance statement.
2.0.0 is also the release in which an incompatible change of the language would be made, by
an accepted RFC.

**Exit criteria.**

- The criteria of 1.2.0 to 1.9.0 hold together on one commit.
- A complete build of a substantial project can be rechecked independently from source to
  evidence, and what remains trusted is listed and reviewed.
- The remaining trust in the correspondence, erasure and native toolchain is stated with
  the evidence for each part (`TRUST.md`).

---

# Implementation phases

The phases are the order in which the layers of the implementation depend on each other.
They are numbered for reference. The last column says which release carries the work that
remains; what exists already is in `STATUS.md`.

| Phase | Exit criterion | Remaining work |
| --- | --- | --- |
| 0 Formal core | The core calculus can be described independently of the production compiler. | 1.2.0 |
| 1 Trusted kernel | Valid proofs are accepted; invalid and malformed ones are rejected, with extensive adversarial tests. | 1.2.0 (M5, M6, M7) |
| 2 Verification IR | C++ functions are represented as proof obligations without depending on surface syntax. | 1.2.0 |
| 3 Clang bridge | Ordinary supported C++ is consumed using Clang semantics while C++L retains its own verification semantics. | 1.2.0 |
| 4 Extension syntax | C++L is syntactically a genuine C++ superset rather than an annotation convention. | 1.2.0 |
| 5 Laws and contracts | A failing implementation cannot compile as fully verified when it violates a Law. | 1.2.0; transported evidence 1.8.0 |
| 6 Dependent and refinement types | Value-dependent relationships participate in real type checking and proof checking. | 1.2.0 |
| 7 Induction and mathematical domains | C++L can prove universal properties of C++ values without enumeration and without redeclaring C++ types. | 1.2.0 |
| 8 Imperative verification | Useful imperative C++ can be verified without rewriting it as a purely functional language. | 1.2.0; lifetime 1.3.0; class templates 1.7.0 |
| 9 Machine arithmetic | Mathematical proofs cannot silently assume arithmetic semantics different from runtime C++. | 1.2.0 |
| 10 Memory model | Verified memory safety claims correspond to actual C++ object and memory behavior. | 1.3.0 |
| 11 UB verification | Verified regions cannot silently depend on UB. | 1.3.0 |
| 12 Automation | Common proof obligations require minimal manual proof code without weakening the kernel model. | 1.2.0; external solvers 1.8.0 |
| 13 Proof certificates | Solver trust is minimized and clearly reported. | 1.8.0 |
| 14 Erasure | Verified C++L produces clean ordinary C++ suitable for normal Clang/LLVM optimization. | 1.2.0 |
| 15 Standard-library specifications | Real applications can use common C++ facilities without dropping immediately into unverified code. | 1.7.0 |
| 16 FFI | Foreign calls have explicit proof/trust boundaries. | 1.4.0, 1.5.0 |
| 17 Concurrency | C++L does not apply unsound sequential reasoning to concurrent C++. | 1.6.0 |
| 18 Developer tooling | Verification is practical during normal development. | 1.8.0, 1.9.0 |
| 19 External authoring interface | Human and AI authors can inspect structured obligations, proof states and dependencies through language-independent interfaces. The kernel independently checks proposed evidence. | 1.8.0 |
| 20 Performance | Verification performance does not change proof meaning. | 1.8.0 |

Not scheduled, because `SPEC.md` defines no semantics for them: induction over signed
machine integers, pointer structures, recursive objects and collections (`SPEC.md`
INDUCT-004), and families whose runtime carrier varies with a symbolic
index (DEP-007). RFC 0040 covers fixed carriers and structural recursion
by expansion into the existing kernel calculus.

---

# V1 release criteria

V1 should not ship as "complete" unless all of the following core properties work together:

- real C++L syntax
- Laws
- mechanically checked proofs
- dependent or indexed relationships
- refinement types
- equality
- induction
- termination
- contracts
- explicit unsafe/trusted boundaries
- proof erasure
- C++ native output
- trust reporting
- enough C++ safety semantics to make demonstrated guarantees meaningful

Some advanced C++ constructs may initially remain outside verified regions.

That is acceptable if the boundary is explicit. For V1 it is RFC 0022: every
construct of `SPEC.md` Annex X is listed as verified or refused, and a test
checks each one (`tests/fixtures/subset/manifest.tsv`). RFC 0022 also fixes the
V1 scope of arithmetic (no shifts or bitwise operators), induction (unsigned
machine integers only) and dependent reasoning (indexed refinements, dependent
contracts and indexed observation; no kernel type families).

It is not acceptable to silently call them verified.

## V1 release gates

The criteria above are release gates. A 1.0.0 release is cut only when every
gate's pass condition holds on the release candidate, the commit the release
would tag. The [V1 status table](STATUS.md#v1-closure) links each gate to
its [evidence](evidence/v1.md) or [release policy](STATUS.md#v1-closure-stability-g17).
Each condition requires a check that runs or a fact another reader can confirm.

In the conditions below, "green" means that every test the named profile
registers passes on the release candidate built from a clean tree.

| Gate | Criterion | Pass condition | Evidence section |
| --- | --- | --- | --- |
| G1 | real C++L syntax | `GRAMMAR.md` describes every accepted form. The conformance tests (`conformance_*`) and `unit_recognizer_test` are green. | "V1 closure: syntax" |
| G2 | Laws, mechanically checked proofs | PROVEN is reachable only through a kernel acceptance of the claim's goal (`TRUST.md` 36.3). The `kernel_*` tests are green. | "V1 closure: Laws and kernel-checked proofs" |
| G3 | dependent or indexed relationships | Every RFC 0022 dependent construct has a verified fixture and a refused twin, and `e2e_safety_subset` is green. | "V1 closure: dependent and indexed relationships" |
| G4 | refinement types | A refinement is entered only by static proof or by `validate<R>(e)` (RUNTIMECHECK-013). `e2e_runtime_validation` and `negative_runtime_validation` are green. | "V1 closure: refinement types" |
| G5 | equality | `e2e_formal_equality` and `negative_formal_equality` are green. | "V1 closure: equality" |
| G6 | induction | Induction over unsigned machine integers is checked by the kernel rule. `e2e_induction` and `negative_induction` are green. | "V1 closure: induction" |
| G7 | termination | `e2e_termination` and `negative_termination` are green. | "V1 closure: termination" |
| G8 | contracts | The `e2e_verified_*`, `negative_verified_*`, `e2e_cross_tu` and `negative_cross_tu` tests are green. | "V1 closure: contracts" |
| G9 | explicit unsafe/trusted boundaries | `e2e_unsafe_boundary`, `negative_unsafe_boundary` and `e2e_trust_closure` are green. | "V1 closure: unsafe and trusted boundaries" |
| G10 | C++ safety semantics | Every Annex X construct is classified. `e2e_safety_subset`, `negative_refused_twins`, `negative_sequence_attacks`, `negative_sequence_generations` and `negative_sequence_boundaries` are green. | "V1 closure: C++ safety semantics" |
| G11 | proof erasure, native output | The erasure and ABI equivalence tests are green in every standard mode they name. | "V1 closure: proof erasure and native output" |
| G12 | trust reporting | The text report, the JSON report and the editor name every category of every claim's closure, and `TRUST.md` 36.3 is current. | "V1 closure: trust reporting" |
| G13 | kernel assurance | `check_sound` holds with no hypothesis, audited closed by `tools/formal/check.sh`. | "V1 closure: kernel assurance, mechanized model" |
| G14 | adversarial testing | The full mutation suite kills every entry, or classifies it equivalent under `MUTATION_TESTING.md` 5. `ci-asan`, `ci-ubsan` and `ci-fuzz` are green. | "V1 closure: adversarial testing" |
| G15 | correspondence TCB | The trusted translation layer is either verified, or stated as TCB in every document and report that describes a PROVEN claim. | "V1 closure: correspondence TCB" |
| G16 | artifact provenance | Interface provenance is authenticated, or is stated as TCB in every report that uses an interface. | "V1 closure: artifact provenance" |
| G17 | stability | `SPEC.md` and `GRAMMAR.md` are frozen at the release version; `STATUS.md` records active kernel development, and the kernel/core version names agree. | "V1 closure: stability" |
| G18 | delivery | The release archive is built, tested, attested and installed on every platform the release claims (`integration_installed_package`). `INSTALL.md` names exactly those platforms. The ABI statement matches `COMPATIBILITY.md`. | "V1 closure: delivery" |

---

# Guiding rule

Implementation may be staged.

The semantic goal must not be weakened merely to make an intermediate milestone easier.

C++L should prefer:

```text
small and sound
```

over:

```text
broad and unsound
```

and then expand verified C++ coverage systematically.
