# RFC 0031: Memory Safety Profile and Verified Resource Capabilities

- **Status:** Accepted. `STATUS.md`: `PARTIAL` (Memory model status, "Profile and claim (RFC 0031)"; the calculus is `PROTOTYPE`, intrinsics and library models `SPECIFIED`).
- **Author:** Matt Czapliński
- **Target version:** C++L 1.3.0, for the entire normative scope. C++L 1.2.0 contains the parts that are implemented and claims nothing beyond the coverage its reports state. What a release claims is set by the evidence and acceptance gates it has passed (MSP-055, section 12): every operation not yet supported is refused by name, and every requirement not yet met is tracked in `STATUS.md`.
- **RFC number:** 0031
- **Affected documents:** `SPEC.md`, `TRUST.md`, `FOUNDATIONS.md`, `GRAMMAR.md` (specification-intrinsic review only), `COMPATIBILITY.md`, `ARCHITECTURE.md`, `DESIGN.md`, `STATUS.md`
- **Related work:** RFC 0014 (storage), RFC 0016 and RFC 0020 (related memory/bounds work), RFC 0017 (cross-translation-unit verification), RFC 0022 (V1 verified subset), RFC 0032 (interoperability, CLI-030 and CLI-031), RFC 0035 (capabilities of a pointer that may be null)

## 1. Summary

C++L shall provide an opt-in memory safety profile in which accepted runtime code establishes memory safety through checked evidence, conservative resource analysis and explicit assurance boundaries.

The profile shall support ordinary C++ ownership, references, pointers, allocation, destruction, RAII in a sequential execution domain as their semantics become soundly verifiable. It shall combine automatic ownership and lifetime reasoning with C++L's existing Laws, contracts and proof machinery.

The long-term objective is memory safety comparable in scope to safe Rust; this RFC establishes only sequential memory safety, without replacing the C++ object model, imposing Rust's exact borrowing restrictions, or introducing mandatory runtime proof machinery.

This RFC distinguishes the eventual language guarantee from the coverage delivered by any individual release. It does not claim that existing C++L releases already provide that guarantee.

## 2. Motivation

C++L already specifies a unified storage model and memory propositions. Its implementation supports selected bounds, initialization, mutation and lifetime checks, but general ownership, provenance, borrowing and destruction remain incomplete. Verification is not automatically transitive across arbitrary C++ code.

A proof of a function's postcondition does not establish that its callers supplied valid memory. A non-null pointer does not establish a live allocation. A function contract does not establish its own premises. These distinctions must remain explicit throughout the compiler and trust report.

The proposed profile makes memory safety an enforceable compilation policy, rather than a collection of optional local checks. It also permits proofs of access patterns that a conservative ownership checker cannot infer automatically.

## 3. Goals and non-goals

### Goals

- Prevent spatial and temporal memory errors in the supported, checked execution domain.
- Establish ownership, provenance, initialization, access validity and aliasing from checked semantics.
- Infer routine resource facts without requiring annotations or manual proofs for ordinary code.
- Admit more complex memory patterns when supported by checked evidence.
- Support incremental adoption in existing C++ codebases and preserve native interoperability.
- Make unchecked dependencies explicit and transitive.
- Extend the existing storage and evidence machinery rather than creating duplicate semantics.
- Preserve proof erasure and introduce no mandatory runtime safety instrumentation.

### Non-goals

- Concurrent memory safety, verified synchronization and the C++ concurrent memory model; these require a separate RFC.

- Replacing C++ with Rust syntax, a new runtime or a garbage collector.
- Accepting every well-formed C++ program under the safety profile.
- Guaranteeing leak freedom, deadlock freedom, termination, functional correctness or absence of all undefined behavior solely from a memory-safety result.
- Treating arbitrary external code, annotations, sanitizers or successful tests as proof of memory safety.
- Changing the behavior of ordinary C++ outside an explicitly selected profile.

## 4. Normative proposal

The identifiers below are RFC identifiers, reconciled with `SPEC.md` rule identifiers as each requirement is specified there. MUST, MUST NOT, SHOULD and MAY have their usual normative meanings in C++L.

### 4.1 Profile selection and compatibility

**[MSP-001]** The memory safety profile MUST be explicitly selectable at compilation/project scope. Translation-unit and module policies MUST have defined composition rules. A stricter enclosing policy MUST NOT be silently weakened by a local setting or imported artifact.

**[MSP-002]** Within the profile, every potentially evaluated runtime operation MUST be covered by checked safety semantics or a deliberately declared boundary. This includes implicit calls, compiler-generated special members, instantiated templates, callbacks and exceptional cleanup.

**[MSP-003]** Unsupported operations, missing evidence and inconclusive analysis MUST reject verification unless covered by a deliberately declared boundary permitted by the selected policy. A strict profile build MUST fail if its requested assurance cannot be established.

**[MSP-004]** Outside the profile, existing C++ and C++L behavior MUST remain unchanged. No new globally reserved identifier, object representation, calling convention or runtime ownership wrapper is required by this RFC.

**[MSP-005]** Safety checking SHOULD be automatic where possible. Functional correctness contracts and termination proofs MUST NOT be mandatory solely because the memory safety profile is selected. Supporting logical facts needed for safety remain mandatory when inference cannot establish them. Existing explicit `verified` obligations remain in force.

#### Proposed activation design

Profile activation is exclusively a compiler/build configuration concern. The driver interface is:

```sh
cppl --cppl-profile=memory-safe main.cpp
cppl --cppl-profile=memory-safe-strict main.cpp
```

| Profile              | Enforcement                                                                                                                                                 |
| -------------------- | ----------------------------------------------------------------------------------------------------------------------------------------------------------- |
| `memory-safe`        | Checked memory semantics by default; existing explicit unsafe boundaries are permitted and reported with their transitive effects and residual assumptions. |
| `memory-safe-strict` | Rejects any unresolved program-specific memory-safety dependency in the claimed checked domain, including unchecked reachable operations.                   |

The option lives in the driver's `--cppl-` namespace with its other options. Clang's own `--profile`, an alias of `-p` (mcount instrumentation), keeps its meaning and is passed through unchanged. The two policy meanings are defined by this RFC. No source-level activation attribute, namespace modifier, pragma, new ownership keyword, borrow type or explicit lifetime parameter is introduced. Build systems must propagate the selected policy through all relevant compilation and link steps; a native compiler silently ignoring the policy is not a valid checked build.

Ordinary functions in the profile acquire memory-safety obligations without requiring `verified`. Explicit `verified` retains its existing semantics and additional obligations. Existing `unsafe` syntax is reused, subject to MSP-025 through MSP-027. Strict mode does not turn an unsafe annotation into evidence.

#### Checked domain and policy composition

**[MSP-041]** A compilation-domain claim MUST cover every runtime-bearing definition emitted or analyzed as a definition in each opted-in translation unit, including definitions not reachable from a known entry point, instantiated templates, implicit special members, lambdas, initialization and cleanup. Uninstantiated templates and discarded branches are not executable definitions; their later instantiations MUST be checked before being admitted. Imported declarations alone are not checked implementations. A dependent template is not certified for all substitutions by checking one specialization.

**[MSP-042]** A linked-domain claim MUST identify its roots and close transitively over all possible execution from those roots, including startup, static and thread-local initialization and teardown where supported, exceptions, callbacks, virtual and indirect calls, runtime registration, and dynamically loaded code. An executable-wide claim MUST include every entry path, not merely `main`. An open library or exported entry point has a modular guarantee conditional on its entry contract and environment until all relevant callers and effects are validated. Unknown targets or external mutation MUST be rejected or declared as boundaries according to policy. No closed-world assumption may be inferred merely from a successful link.

**[MSP-043]** Profile strength is ordered ordinary < memory-safe < memory-safe-strict. The strongest applicable enclosing build policy governs every unit in its requested compilation domain; imported code outside that domain is admitted only through validated compatible summaries or permitted explicit boundaries. Compilation and link artifacts MUST record policy, domain, semantic configuration and unresolved dependencies. Link validation MUST check actual symbol/implementation binding, including interposition, overrides and dynamic loading where supported, through the library evidence binding of RFC 0032 CLI-030; no second binding mechanism is introduced. Missing, stale or incompatible evidence MUST fail strict closure. A checked unit does not confer checked status on its caller, its dependencies or its containing executable. A build claiming executable-wide assurance MUST perform closure validation; a compile-only build MUST report only modular assurance. Stronger policy cannot be weakened by an artifact or local option.

**[MSP-044]** Strict mode MUST reject reachable unchecked execution and unproved program-specific safety assumptions, including manually supplied library behavioral models not independently established. It MAY rely only on the explicit, versioned baseline TCB and environmental assumptions described in section 9, and on checked modular entry contracts whose premises are discharged at every call within a closed claim. Open entry contracts MUST be reported as conditional interfaces, not unconditional executable guarantees. A strict compilation may produce such an interface certificate but MUST NOT report a closed claim until its premises are discharged. Permissive mode MUST also reject missing evidence unless a boundary is explicitly authorized by existing mechanisms; permissive mode is not silent fallback.

### 4.2 Unified storage and resource state

**[MSP-006]** The implementation MUST extend the existing place, region, version, effect and invalidation model. Allocation identity, object lifetime and address equality MUST be distinguished. Reuse of an address MUST NOT restore expired evidence.

**[MSP-007]** Every modeled access MUST establish the applicable object lifetime, provenance, bounds, alignment, type/access legality, initialization and access permissions. A write that initializes storage need not establish a prior initialized value unless the operation also reads it.

**[MSP-008]** Ownership and access permission MUST be distinguished. A pointer may designate storage without owning it or having permission to access it. Ownership of an allocation MUST NOT imply that every subobject is alive or initialized.

**[MSP-009]** Resource evidence MUST originate from checked construction/allocation, valid derivation, verified transfer or an explicitly classified assumption. A demanded capability MUST NOT create its own evidence. Ordinary logical contraction or ghost operations MUST NOT duplicate exclusive permissions.

**[MSP-010]** `readable` and `writable` MUST retain their existing specified meanings. Their use MUST be justified in the applicable resource state and path. A checked contract may describe a required capability but MUST NOT manufacture it at the caller.

#### Proposed specification vocabulary

Reuse existing `expects`, `ensures`, `readable`, `writable`, `old`, `law`, `proof` and `ghost` wherever their existing semantics permit. The overarching design principle is minimum language extensions, maximum compiler intelligence. Ordinary C++ declarations and operations are the primary input to inference; annotations are only needed when the required evidence cannot otherwise be established or communicated across an interface.

The following specification-domain intrinsic names and arities are proposed by this RFC. Their implementation MUST reuse existing equivalent semantic machinery and preserve contextual recognition, contract grammar and the resource calculus.

| Intrinsic                 | Required meaning                                                                                                                                                                                    |
| ------------------------- | --------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------- |
| `owns(p)`                 | Resource-sensitive ownership/release authority for the designated resource; not a freely duplicable logical proposition. Does not alone establish the correct deallocation form or allocation base. |
| `disjoint(p, n, q, m)`    | Checked non-overlap of valid designated storage ranges, with extent units defined consistently with existing range capabilities.                                                                    |
| `alive(p)`                | Active designated object lifetime, not mere non-nullness or numerical address equality.                                                                                                             |
| `aliases(p, q)`           | Designation of the same live object; does not itself confer access permissions.                                                                                                                     |
| `borrows(result, source)` | Checked dependency of returned access on source storage/lifetime and applicable invalidation events; does not create permissions or require exclusive borrowing.                                    |

These intrinsics MUST NOT become globally reserved identifiers or runtime functions. Observational facts must remain tied to the relevant resource state. Contract satisfaction must be established at call sites; annotations cannot manufacture evidence. An incremental release MAY defer unsupported intrinsics, but MUST reject their use rather than accept unchecked evidence. Full RFC conformance requires all five intrinsics.

**[MSP-045] Resource contract grammar.** In this profile, `owns`, resource-bearing `readable` and `writable`, and `borrows` are admitted as positive top-level conjunctive contract clauses in `expects` and `ensures` (subject to the narrower `borrows` restriction below), including a single clause and parenthesized conjunctions. The existing `&&` spelling is retained: the contract checker flattens these conjunctions and checks the combined resource requirements against one consistent resource state, with ordinary logical conjuncts checked in the corresponding state. This is not a new Boolean connective or a general separating conjunction. Repeated or overlapping requirements MUST NOT manufacture authority; compatible observations may share an existing witness, but independent transfers MUST satisfy the resource composition rules. Resource clauses MUST NOT occur under negation, disjunction, implication, quantification, arbitrary Boolean functions or unrestricted logical substitution/contraction, with the one exception of the guarded nullable capability below. Unsupported forms MUST be diagnosed.

**[MSP-056] Guarded nullable capability.** The precondition forms of RFC 0035 (`SPEC.md` VERIFIED-046), `p == nullptr || C(p)` and `p != nullptr ==> C(p)`, where `p` is a pointer parameter and `C(p)` is `readable(p)` or `writable(p)`, are admitted in the profile. They are not a Boolean disjunction or implication over resources: each is one branch-specific resource rule. On entry, the callee's resource state holds `C(p)` only on the routes where a test of `p` against the null pointer selects `p` not null, and holds nothing from the clause on the routes where `p` is null or untested. The caller owes `C(p)` only for an argument it has not established to be null, and meets it only with a capability it holds on that same route; a capability held under a test meets only an obligation owed under a test. No authority is created on either branch, and the clause cannot be split, duplicated or moved to another pointer. Other guarded forms, including sized ranges, `owns` and `borrows`, are refused until a rule of their own is specified. The resource calculus states this rule as a judgment conditioned on the null test (section 5), and the certificate checker checks it as such (MSP-048). `owns` MUST NOT be a runtime Boolean or ordinary law/proof proposition. Existing ordinary logical constructs and existing out-of-profile capability syntax retain their specified behavior; the new profile MUST NOT silently reinterpret previously accepted contracts. `alive`, `aliases` and `disjoint` are observational predicates, usable in supported specification expressions only with checked state/version dependencies; exporting or snapshotting an observation does not preserve current validity. `result` is permitted only where the existing result binding is valid. `borrows` is initially an `ensures` clause with the returned access path as its first operand; arbitrary borrow preconditions and nested return paths are deferred unless explicitly modeled by existing grammar and checked semantics.

**[MSP-046] Contract transfer.** Entry clauses require authority supplied by the caller; the callee receives only the authority justified by the checked call transition. Exit clauses describe guarantees for the corresponding outcome, not freshly minted resources. The checker MUST account for retained, transferred, consumed and invalidated resources on all exits, including those not explicitly mentioned in a postcondition, using checked effect summaries and frame rules. Unmentioned authority MUST NOT be implicitly duplicated or restored. Exceptional outcomes use checked summaries, not normal `ensures` clauses. A borrow dependency can be exported only with evidence of a valid source resource and its actual lifetime relation; it grants no access permission by itself.

**[MSP-047] Contextual resolution.** Ordinary C++ identifiers and calls retain their meaning outside specification contexts. The new intrinsics are recognized only as unqualified calls of the specified arity in their permitted specification positions, using the existing contextual recognizer and resolved operand types. Ordinary C++ lookup (including overload resolution and ADL where applicable) MUST be considered before selecting a new intrinsic: if a viable ordinary C++ interpretation and a valid intrinsic interpretation coexist, reject with an ambiguity diagnostic; if only the ordinary interpretation exists, preserve it subject to existing verification restrictions; if only the intrinsic interpretation exists, use it. Explicitly qualified calls, member calls and calls through function objects MUST NOT be reinterpreted as intrinsics. Existing contextual precedence and existing `readable`/`writable` resolution MUST remain unchanged; any conflict with the frozen grammar MUST be reconciled explicitly before adoption, not by silent precedence changes. Malformed or unsupported intrinsic uses MUST NOT fall back to unchecked calls. Diagnostics MUST explain how to qualify an ordinary call or rename a colliding declaration to express the intrinsic unambiguously.

#### Intrinsic checking and inference requirements

- `owns(p)` MUST denote resource-sensitive authority over the identified resource. Contract entry and exit MUST account for transfer, retention or consumption of that authority; copying a pointer or repeating a clause MUST NOT duplicate authority. Deallocation additionally requires the appropriate allocation identity, base, form and lifetime checks.
- `disjoint(p, n, q, m)` MUST establish non-overlap using checked storage identities and ranges. Extents MUST follow existing range capability conventions, including defined zero-length behavior and checked arithmetic. Distinct pointer values alone are insufficient.
- `alive(p)` MUST establish the applicable active object lifetime, including provenance and lifetime generation; it MUST NOT imply initialization or access permission.
- `aliases(p, q)` MUST establish designation of the same live object under the resolved pointer/reference semantics. It MUST NOT imply writable access or substitute for a range-overlap analysis.
- `borrows(result, source)` MUST establish the returned access path's dependency on the designated source resource, including storage identity, lifetime and applicable invalidation events. The dependency MUST be preserved across copies, reborrows, calls and exported summaries. It MUST NOT grant ownership, readability, writability or exclusivity. The second operand identifies the source resource through its supported access path, not necessarily the lifetime of a particular wrapper object. Moves, destruction and invalidation MUST follow the modeled C++ semantics rather than blanket lexical rules.

Routine ownership, aliasing and lifetime relationships MUST be inferred wherever the supported semantics establish them. Explicit clauses communicate or constrain evidence; they MUST NOT be required merely to repeat an already established fact. At interfaces, inferred summaries MAY communicate equivalent checked facts without handwritten annotations. If inference fails, the compiler MUST reject the operation unless adequate checked evidence or an allowed explicit trust boundary is provided.

### 4.3 Ownership, borrowing and aliasing

**[MSP-011]** The verifier MUST track authority to destroy objects and release allocations, independently from ordinary pointer copying. Release authority MUST NOT be duplicated, used after consumption or exercised while incompatible access obligations remain.

**[MSP-012]** Shared reads MAY coexist when their validity is stable. Conflicting accesses MUST be excluded through ownership, non-overlap, sequencing or another sound checked sequential argument.

**[MSP-013]** Mutable aliases are not intrinsically forbidden. They MAY be accepted where the checker establishes that each evaluated access is valid, including its effects on other aliases. Unresolved aliasing MUST cause conservative invalidation or rejection, not an assumed disjointness fact.

**[MSP-014]** Borrowed access MUST be bounded by the lifetime and validity of its originating resource. Returning, storing or capturing a borrow MUST establish that its later use cannot exceed those bounds. Reborrowing MUST NOT create additional authority.

**[MSP-015]** The checker MUST support sound splitting and recombination of permissions for disjoint subobjects or ranges. Overlap, integer overflow in range calculations and invalid pointer arithmetic MUST be accounted for. Shared read permissions MUST NOT be converted into exclusive access while conflicting permissions remain live.

**[MSP-016]** Moves MUST follow the resolved C++ operation. The verifier MUST NOT interpret `std::move` itself as a transfer or assume every moved-from object is empty or unusable. Subsequent use MUST satisfy the actual resulting state and operation preconditions.

### 4.4 Lifetime, allocation and destruction

**[MSP-017]** Storage acquisition, object construction, object lifetime end and storage release MUST be separately modeled. Automatic storage, dynamic storage, temporaries, subobjects and static/thread-local storage MUST follow the selected C++ semantics when supported.

**[MSP-018]** Destruction, deallocation, replacement, reallocation and other lifetime-ending events MUST invalidate affected access evidence. Object replacement and `std::launder` MUST follow actual C++ rules; numerical address equality is insufficient.

**[MSP-019]** Dynamic allocation and release MUST account for allocation failure, matching allocation/deallocation forms, array extents, custom allocators and deleters, and exceptional control flow. Unsupported forms MUST be rejected or explicitly bounded by trust.

**[MSP-020]** RAII MUST be checked on every reachable exit, including exception unwinding and partially completed construction. Implicit destructor calls MUST be included in effect and boundary analysis. Explicit destruction MUST NOT allow later implicit double destruction.

**[MSP-021]** Escaping references, pointers, views, iterators and callbacks MUST retain their originating lifetime dependencies. Scope exit, container mutation and asynchronous execution MUST NOT silently discard these dependencies.

### 4.5 Calls and assurance boundaries

**[MSP-022]** A call MUST establish the resolved callee's required resource preconditions and apply its checked effects, resource transfers, invalidations and normal/exceptional outcomes. Opaque behavior MUST NOT be assumed pure or memory-safe.

**[MSP-023]** Checked summaries MUST identify the exact semantic entity, specialization, contract, relevant dependencies and implementation identity. Existing cross-translation-unit verification and artifact validation mechanisms MUST be reused and extended to resource effects.

**[MSP-024]** Virtual dispatch, indirect calls and callbacks MUST have checked guarantees for all possible targets or a sound target-independent contract whose implementations are verified against it. Otherwise they constitute an explicit boundary.

**[MSP-025]** Existing `unsafe` and `trusted` mechanisms MUST retain distinct meanings. Unchecked execution and assumed propositions MUST be reported with their transitive dependencies. Neither may silently acquire an unconditional memory-safety classification.

**[MSP-026]** An unchecked operation that may modify or invalidate resources MUST invalidate all affected evidence. Returning from an unsafe region MUST NOT automatically restore prior ownership or lifetime facts. Re-entry into checked reasoning requires justified resource facts or explicit residual trust.

**[MSP-027]** The implementation MUST offer a policy that forbids unresolved unsafe/trusted program-specific memory dependencies in the claimed checked domain. Foreign callers of exported functions, native libraries and shared mutable state MUST be accounted for; checking a callee alone cannot validate arbitrary incoming pointers. Trusted platform/toolchain semantics remain explicit baseline assumptions.

### 4.6 Standard library integration

**[MSP-028]** Standard-library models MUST be bound to the selected C++ mode and applicable implementation assumptions. They MUST express memory-relevant preconditions, effects, exceptions and invalidation behavior; a type name alone MUST NOT grant assurance.

Initial targets include `std::unique_ptr`, `std::make_unique`, `std::array`, `std::vector`, `std::string`, `std::span` and standard iterators where available. Subsequent coverage MUST include shared ownership (`shared_ptr`, `weak_ptr`), views, associative containers and custom allocators/deleters. Shared ownership MUST distinguish the control block, stored pointer and owned object.

### 4.7 Sequential execution restriction

MSP-029 through MSP-031 are reserved for a separate concurrency RFC and impose no implementation obligations under RFC 0031.

**[MSP-032]** The checked domain MUST exclude concurrent access or execution capable of interfering with its state. Thread creation, asynchronous callbacks, signal handlers, shared-memory interference, and hidden concurrency through library or foreign calls MUST be rejected unless a checked sequential abstraction or an explicitly permitted boundary establishes isolation under the selected policy. Merely checking one thread is insufficient. No claim of data-race freedom or general concurrent memory safety follows from this RFC. The resource calculus SHOULD avoid unnecessary restrictions on future extension, but concurrency is not an acceptance or delivery dependency.

### 4.8 Proof erasure

**[MSP-033]** Ownership evidence, borrow information, capability certificates and safety annotations MUST have no runtime representation after erasure, except explicitly requested runtime-bearing validation mechanisms already permitted by C++L.

**[MSP-034]** The profile MUST NOT implicitly insert reference counting, bounds checks, locks, allocations, copies or destruction operations. Existing C++ operations retain their original semantics and cost. Erasure MUST preserve required observable behavior and ABI within existing compatibility guarantees; identical optimized machine code is not required where the native compiler legitimately varies its output.

## 5. Formal foundation

The following is a proposed semantic shape, not a new source grammar or an assertion that the current kernel already implements it.

Let `S` denote the modeled C++ runtime state, `R` the resource evidence state and `Gamma` the logical/path context. A resource judgment has the form:

```math
\Gamma; R \vdash op : R'
```

A successful judgment requires the operation's applicable C++ defined-behavior conditions and establishes a resource transition valid for every represented runtime outcome.

The resource model should express allocation and lifetime identity, extent, initialization, access permissions, release authority, alias dependencies and logical versions. A partial composition operation on resources should permit disjoint ownership and compatible shared access while excluding conflicting authority. Fractional permissions are one candidate for expressing shared reads; their use is not mandatory if an equivalent sound formulation is demonstrated.

For every supported operation, the intended local soundness result is:

```math
\operatorname{Valid}(S,R) \land
\operatorname{Checked}(\Gamma,R,op,R') \land S\models\Gamma
\Longrightarrow
\operatorname{MemoryDefined}(S,op)
```

For every corresponding normal or exceptional transition to `S'`, the appropriate output resource state must satisfy `Valid(S',R')`. Exceptional outcomes may have distinct resource states; the notation above abbreviates this family of judgments.

The guarded nullable capability (MSP-056) enters the resource state only through a null test. For an entry clause `p == nullptr || C(p)` and a test of `p` with branches `t` (not null) and `f` (null):

```math
\frac{\Gamma, p \neq \mathrm{null};\ R \uplus C(p) \vdash t : R_t \qquad \Gamma, p = \mathrm{null};\ R \vdash f : R_f}
     {\Gamma;\ R \vdash \mathrm{if}\ (p \neq \mathrm{null})\ t\ \mathrm{else}\ f : R_t \sqcap R_f}
```

where `R ⊎ C(p)` is defined only if `C(p)` is compatible with `R`, and `R_t ⊓ R_f` keeps only the resources both branches hold at the join. Outside such a test, the clause contributes nothing to `R`.

The global theorem should establish, by composition over execution, that every finite prefix of a checked execution is free from the modeled memory errors, conditional on the initial-state validity, selected semantics, correspondence and declared trusted assumptions. The theorem is sequential and requires absence of unmodeled interference. It MUST establish progress or a defined terminal outcome for each covered step; an invalid execution MUST NOT be made safe by omitting its transition from the model.

**[MSP-035]** Resource checking MUST have a formal semantics and explicit TCB classification. The implementation MAY use a dedicated resource calculus, as already permitted by `TRUST.md` section 15. It MUST NOT weaken or bypass the existing logical kernel.

**[MSP-036]** Formalization MUST use the repository's existing plain Coq development and approved standard-library dependencies. Iris, VST and external verification frameworks MUST NOT be introduced. Coq MUST establish soundness of resource rules and of the certificate-checking procedure, including composition, transfer, invalidation, control-flow coverage and interaction with logical evidence. No `Admitted`, unproved project-specific axioms or unchecked proof shortcuts may discharge these obligations; assumptions MUST be enumerated and audited. Checker implementation correspondence and source-to-model correspondence MUST be addressed separately. A proof of an abstract calculus is not proof that the production checker implements it correctly.

**[MSP-048] Independent evidence checking.** Every accepted resource judgment and all required control-flow coverage MUST be independently rechecked by a small, auditable resource certificate checker integrated with existing evidence validation. The inference engine, optimizer of evidence and external solvers MUST NOT be authoritative for acceptance. The checker MUST reconstruct or independently validate obligations and their coverage against the canonical modeled program, including implicit operations, branch feasibility, loops, calls and exceptional exits. It MUST reject missing, malformed, contradictory, stale or unsupported certificates, and MUST fail closed on resource exhaustion. It MUST NOT trust a producer-supplied list of obligations as complete. Resource certificates MUST bind exact modeled operations, control-flow edges, input/output resource states, rule applications, logical evidence, imported summaries, actual implementation identities and semantic configuration. The existing logical kernel MUST check logical evidence under its own rules. A certificate may be compact or reconstructed from a trace; encoding is an implementation choice, independent checking is not. Cached and imported certificates MUST be revalidated or accepted through an existing integrity mechanism that establishes equivalent checked identity and validity; producer assertions or signatures alone do not prove soundness.

**[MSP-049] Checker correspondence.** The executable checker MUST be the formalized checker (through validated extraction or equivalent established correspondence), or its implementation MUST have a separately established correctness argument covering every acceptance path. Any remaining trusted correspondence MUST be explicitly classified under section 9; a formal checker soundness claim MUST NOT be made for an unrelated production implementation. An abstract proof alone is insufficient for full RFC conformance.

**[MSP-037]** Automated inference and solvers MAY propose evidence. Acceptance MUST depend on sound checking, not solver confidence. Resource-dependent logical facts MUST remain scoped to valid resource states and versions; they MUST NOT become timeless facts through export, caching or ghost reasoning.

**[MSP-050] Defined execution.** The safety argument MUST establish the C++ defined-behavior conditions necessary for correspondence of the entire checked execution, including non-memory undefined behavior that could invalidate compiled execution guarantees (for example signed overflow, invalid shifts or unsequenced conflicting operations). An operation with unresolved UB MUST be rejected or explicitly bounded under permissive policy; absence of a modeled memory error alone is insufficient. Strict mode MUST NOT treat absence of unrelated UB as an unproved program-specific premise. Defined implementation choices MUST be bound to the semantic configuration. This requirement does not imply functional correctness, termination or leak freedom.

**[MSP-051] Constant evaluation.** Compile-time-only evaluation is outside the runtime resource domain, but MUST be subject to the selected C++ implementation's required constant-expression validity checks. Its results, including generated values and any lifetime/provenance relevant to runtime, MUST be represented faithfully in the checked initial state or rejected. `constexpr` functions evaluated at runtime are checked as ordinary runtime definitions; `consteval` and discarded branches do not create runtime certificates for unevaluated code. Unsupported or extension-dependent constant evaluation affecting runtime safety MUST fail closed or be explicitly classified under permitted trust. No constant evaluation may fabricate a runtime capability.

## 6. Illustrative examples

Examples use ordinary C++ or existing C++L contract syntax extended with the proposed specification intrinsics, and assume the selected compiler profile is enabled. No source annotation is necessary for profile activation. They describe intended acceptance after the relevant coverage is implemented, not current compiler behavior.

### 6.1 Ownership and RAII: accept

```cpp
#include <memory>

int example() {
    auto owner = std::make_unique<int>(42);
    int& value = *owner;
    return value;
}
```

The borrow is used while the object is alive. Destruction follows ordinary RAII, including the exceptional allocation path. Library examples assume the required summaries are established under the selected policy; a manually trusted model yields only conditional assurance in permissive mode.

### 6.2 Use after release: reject

```cpp
#include <memory>

int example() {
    auto owner = std::make_unique<int>(42);
    int* p = owner.get();
    owner.reset();
    return *p;
}
```

The reset invalidates the pointee's lifetime evidence. Non-nullness of `p` cannot recover it.

### 6.3 Disjoint mutable access: accept

```cpp
#include <array>

void example() {
    std::array<int, 2> data{1, 2};
    int& a = data[0];
    int& b = data[1];
    a = 10;
    b = 20;
}
```

The checker establishes disjoint element places. More complex disjointness may be established with C++L proof evidence.

### 6.4 Aliases with sequenced access: accept

```cpp
int example() {
    int x = 1;
    int& a = x;
    int& b = x;
    a = 2;
    b = 3;
    return a;
}
```

Both references designate the same live object. Sequential writes are legal C++; the checker must invalidate stale value facts rather than impose an unnecessary global ban on mutable aliases.

### 6.5 Iterator invalidation: reject

```cpp
#include <vector>

int example() {
    std::vector<int> values{42};
    auto it = values.begin();
    values.clear();
    return *it;
}
```

The iterator no longer designates a live element.

### 6.6 Dangling reference: reject

```cpp
const int& example() {
    int local = 42;
    return local;
}
```

The returned reference outlives its referent.

### 6.7 Explicit returned borrow contract

```cpp
#include <vector>

verified const int* first(const std::vector<int>& v)
    expects (v.size() > 0)
    ensures (borrows(result, v) && readable(result))
{
    return v.data();
}
```

The contract exports both a checked storage dependency and a readable capability. Clearing the vector invalidates the element lifetime; a subsequent dereference of the returned pointer MUST be rejected. The borrow clause alone does not establish readability. An equivalent inferred summary SHOULD suffice for ordinary functions where no explicit contract is required.

### 6.8 Ownership consumption: insufficient modular contract and positive inference

```cpp
verified void destroy(int* p)
    expects (owns(p))
{
    delete p;
}
```

This declaration alone is insufficient to certify a general modular `destroy` implementation: `owns(p)` does not establish scalar allocation form, base or destruction conditions. It MUST be rejected unless those facts are established by additional checked premises or a specialization of the checked summary with the required resource shape. A call-site proof alone cannot retroactively certify an unrestricted callee summary. A positive inference example is:

```cpp
void destroy_local() {
    int* p = new int(42);
    delete p;
}
```

The allocation establishes the exact release authority and matching scalar form; the successful deletion consumes it. Allocation failure and cleanup follow the selected C++ semantics.

## 7. Assurance reporting

**[MSP-038]** Reports MUST distinguish at least the following semantic outcomes (names and encoding to be integrated into existing report schemas):

| Outcome                   | Meaning                                                                                                                                                                              |
| ------------------------- | ------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------ |
| Checked memory safety     | All required obligations for the declared closed sequential domain are discharged, with no unresolved program-specific memory assumptions; explicit baseline TCB assumptions remain. |
| Conditional memory safety | Checked obligations depend on open entry contracts or explicitly identified external contracts or trust assumptions beyond the baseline.                                             |
| Unchecked                 | No memory-safety guarantee is established for the affected execution domain.                                                                                                         |
| Rejected                  | Required evidence or semantic coverage is absent, invalid or inconclusive.                                                                                                           |

**[MSP-039]** Reports MUST identify checked scope, supported feature coverage, boundary locations, transitive assumptions, toolchain/model identity and uncovered code. A conditional result MUST NOT be promoted to an unconditional result by aggregation, linking or artifact reuse.

**[MSP-040]** Existing `PROVEN` results MUST retain their defined logical meaning. A memory-safety claim MUST NOT be inferred merely from a count of proved propositions or a successful build in ordinary compatibility mode.

## 8. C++ interoperability

| Area                | Effect of the profile                                                                                                                                                                                       |
| ------------------- | ----------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------- |
| Ordinary C++        | Unchanged outside the profile (MSP-004). Inside it, ordinary code is accepted only where its memory operations are checked or a declared boundary covers them (MSP-002, MSP-003).                           |
| Templates           | Each instantiation the domain uses is checked as instantiated (MSP-002), and its summary names the exact specialization (MSP-023).                                                                          |
| Overload resolution | Clang resolves overloads and implicit conversions; the checker follows the resolved operation, including implicit calls (MSP-016, MSP-022).                                                                 |
| ABI                 | No new object representation, calling convention or runtime ownership wrapper (MSP-004), and nothing is inserted at run time (MSP-034).                                                                     |
| Standard library    | Through models bound to the selected C++ mode; a type name alone grants nothing (section 4.6, MSP-028).                                                                                                     |
| `constexpr`         | The RFC states obligations for potentially evaluated runtime operations (MSP-002). Constant evaluation and runtime-relevant results are governed by MSP-051.                                                |
| Exceptions          | Exceptional outcomes and cleanup are in scope (MSP-019, MSP-020, MSP-022). C++L's exceptions model is `PARTIAL` today: unwinding into a verified continuation (`SPEC.md` K.2) is not modeled (`STATUS.md`). |
| FFI                 | Foreign callers of exported functions and native libraries are boundaries (MSP-027). Library evidence is bound to the linked implementation by RFC 0032 CLI-030, and RFC 0032 CLI-031 makes this RFC the one trust policy for Objective-C++ units, C interfaces and native libraries. |

## 9. Trust impact

**[MSP-052]** The baseline TCB MUST be explicitly versioned and enumerated in each assurance claim: the existing logical kernel, small resource certificate checker, trusted source-to-model and erasure correspondence, selected C++/ABI/runtime and toolchain semantics, and stated hardware/environment assumptions necessary for the modeled execution. Existing `TRUST.md` classifications, including TCB-CAP-001 and TCB-MEM-001 through TCB-MEM-005, MUST be reconciled with actual acceptance dependencies. A baseline assumption MUST NOT be used to disguise arbitrary application or library behavior. The inference engine is outside the TCB only insofar as all of its safety-relevant outputs and coverage are independently checked. Any unvalidated translation or preprocessing remains trusted; signatures, successful testing and Coq proofs of unrelated abstract models do not remove it.

**[MSP-053]** Library and foreign-code summaries MUST distinguish (a) checked implementation summaries bound to actual implementations, (b) manually asserted or externally supplied behavioral models, which are trusted assumptions, and (c) unsupported behavior, which is unchecked. A manually written model of `std::vector` or `std::unique_ptr` is not a baseline guarantee merely because it names a standard type. Strict closed assurance permits (a) and explicit baseline semantics only; category (b) is conditional and is not admitted in strict closed claims unless independently established against the selected implementation. Model obligations include exceptional effects, allocation, callbacks and invalidation. Existing `trusted` declarations and `unsafe` boundaries MUST enter the transitive trust report and cannot be relabeled as checked by certificate packaging.

**[MSP-054]** Unchecked execution may have arbitrary memory effects, including UB, corruption and hidden interference. In permissive mode the checker MUST invalidate all evidence potentially affected; when effects cannot be soundly bounded, invalidate the entire affected resource state, including dependent logical facts and outstanding aliases. Re-entry MUST require checked reconstruction from valid resources under explicitly stated residual assumptions, or an independently checked boundary contract establishing the necessary state. A pointer check, null check or local revalidation cannot establish that earlier unchecked execution was defined or that arbitrary memory corruption did not occur. A claim spanning such execution remains conditional or unchecked, never unconditional. Strict mode MUST reject reachable unchecked execution rather than attempt recovery.

The independent certificate architecture is mandatory (MSP-048); only its representation and implementation details remain open. The trusted checker and correspondence obligations are distinct. Reports MUST expose the exact assumptions on which a result depends, including any trusted native compilation and platform semantics. Neither the sequential theorem nor certificate validation establishes the correctness of an arbitrary native compiler.

## 10. Diagnostics

- A refusal names the operation, its location, the evidence or semantics that could not be established, and the rule it fails (MSP-003). A missing fact is never reported as an assumed one.
- Constructs the profile does not support are refused by name, as V1 refuses constructs outside its subset (RFC 0022), so a diagnostic distinguishes "not modeled" from "modeled and violated".
- Where it can, a rejected resource claim names the event that ended the evidence, such as the `reset` in section 6.2 or the `clear` in section 6.5.
- In `memory-safe-strict`, a failed build names each unresolved boundary and the dependency that reaches it (MSP-027).
- Diagnostic names and encodings follow the existing diagnostic and report schemas (MSP-038).

## 11. Implementation strategy

Work may proceed in parallel where semantic interfaces are agreed. Integration gates are dependency-ordered; no milestone requires an artificial version-number delay.

| Workstream                   | Deliverable                                                                                                                                                          |
| ---------------------------- | -------------------------------------------------------------------------------------------------------------------------------------------------------------------- |
| A. Policy and boundaries     | Opt-in profiles, defined domain, closure, strict trust policy and reporting.                                                                                         |
| B. Resource foundation       | Extend existing places/regions with lifetime identity, provenance, permissions and resource transitions; plain Coq calculus, certificate checker and correspondence. |
| C1. Exceptional control flow | Normal and exceptional edges, propagation, unwinding, partial construction and cleanup.                                                                              |
| C2. Sequential memory        | References, pointer arithmetic, allocation, moves, construction, destruction and RAII.                                                                               |
| D. Library coverage          | Checked or explicitly classified library summaries, iterators, views, allocators and sequential shared ownership.                                                    |
| E. Cross-unit assurance      | Existing metadata/link validation extended to resource summaries, indirect calls and transitive trust.                                                               |
| F. Reserved                  | Concurrency is a separate RFC, not a workstream of RFC 0031.                                                                                                         |
| G. Validation                | Correspondence, negative testing, erasure, performance and formal soundness gates.                                                                                   |

**[MSP-055]** Policy/domain interfaces and the resource evidence contract MUST be established before integrating independent workstreams. The small checker and its coverage checks MUST gate acceptance of each resource feature. C1 MUST establish exceptional control flow, unwinding, partial-construction cleanup and implicit destructor effects before C2 or D can claim general RAII support. Restricted earlier implementations MAY accept only paths whose non-throwing behavior or fully modeled exceptional outcomes are established, and MUST reject all others. A `noexcept` declaration alone does not establish absence of throws or cleanup effects. Cross-unit or executable-wide claims MUST be gated on E and actual link closure. No workstream may create a second independently authoritative storage model or proof engine.

Incremental releases MAY expose explicitly documented subsets with fail-closed behavior and applicable gates satisfied. Full RFC acceptance as implemented requires the sequential requirements and all five intrinsics; concurrent verification is excluded. No release may advertise general Rust-equivalent memory safety on the basis of this sequential RFC alone.

## 12. Acceptance criteria

Every supported operation requires positive cases, nearest-invalid negative cases and cross-feature interaction tests. The following are mandatory test families before claiming the corresponding coverage:

- Out-of-bounds reads/writes, one-past dereference, null dereference, alignment, illegal provenance and type access.
- Uninitialized reads, partial initialization, invalid object representation and illegal lifetime transitions.
- Use-after-free, use-after-scope, double-free, mismatched deallocation, address reuse and escaping temporaries.
- Forged capabilities, duplicated release authority, invalid permission recombination, overlapping ranges and stale logical facts.
- Positive and negative cases for all five proposed intrinsics, including forged borrow summaries, address reuse, zero-length ranges, ownership consumption, and inferred versus explicit contract equivalence.
- Both compiler profiles, existing unsafe syntax, contextual identifier compatibility, and rejection of unchecked reachable dependencies in strict mode.
- Valid and invalid moves, nested RAII, custom deleters, exceptional cleanup and partial construction.
- Container invalidation, iterator/view escapes, shared ownership and weak-pointer lifetime transitions.
- Unsafe/trusted boundary effects, foreign calls, virtual dispatch, callback escapes and transitive unverified dependencies.
- Cross-unit contract mismatch, stale metadata, wrong specialization, invalid cache reuse and incorrect link binding.
- Rejection of unsupported concurrent execution, asynchronous interference and hidden concurrency; no concurrent safety claim.
- Checked-domain closure: unused opted-in definitions, implicit operations, startup/teardown, open entry contracts, unresolved callbacks, actual link binding and mixed-policy artifacts.
- Independent certificate mutation: omitted operations/edges, forged feasibility, invalid resource transfer, exceptional-edge omissions, incorrect logical premises, stale identities, malformed encodings and resource exhaustion.
- Contract grammar: positive conjunctions, duplicate and overlapping authority, forbidden Boolean nesting, contextual collisions, qualified calls, ADL and ordinary out-of-profile compatibility.
- Strict rejection of unverified library models and unresolved program-specific premises; permissive trust propagation and unsafe re-entry after unknown effects.
- Constant evaluation and runtime `constexpr` calls, non-memory UB affecting correspondence, and rejection of unsupported semantic configurations.
- Erasure and observable-behavior equivalence, ABI checks within declared guarantees and ordinary C++ compatibility regressions.

Sanitizers and fuzzing SHOULD supplement these tests but MUST NOT substitute for evidence or formal checking. Mutation tests SHOULD demonstrate that disabling a required resource rule causes its corresponding negative fixtures to fail the test suite.

The release gate also requires:

1. No silent fallback from a strict requested assurance to unchecked execution.
2. Plain Coq resource-rule and certificate-checker soundness, audited assumptions, actual checker correspondence, independent coverage validation and documented source-to-model correspondence.
3. Independently reviewed trust classification, resource invalidation paths, library assumptions and policy/domain closure; no unclassified safety-relevant dependencies.
4. Representative real C++ workloads exercising the supported profile.
5. Measured compilation time and memory overhead against a recorded baseline; no new mandatory runtime proof cost.
6. Documentation and reports consistent with actual implemented coverage.

## 13. Alternatives considered

- **Exact Rust borrow checker:** mature design inspiration, but a direct transplant could reject valid C++ alias patterns or require different language semantics. Prefer sound resource reasoning with conservative inference and explicit evidence.
- **Pure theorem proving without resource analysis:** does not by itself establish the origin, linearity or lifetime of permissions. Routine safety would also impose excessive proof burden.
- **Runtime instrumentation as the default:** useful for validation, but incompatible with the intended erased, compile-time assurance unless explicitly requested.
- **Separate memory-safe dialect or mandatory wrapper types:** would undermine incremental adoption and the existing C++ object model.
- **A dedicated resource calculus integrated with existing verification:** recommended. Preserves the logical kernel boundary while allowing independently checked memory evidence.

## 14. Drawbacks

- **Adoption cost.** Every potentially evaluated operation in the domain must be covered (MSP-002), so until coverage grows the profile rejects most existing C++ code, and the first useful domain is small.
- **Trust growth.** The small resource checker and any unverified correspondence add to the TCB; manually asserted library models add conditional trust in permissive mode (section 9).
- **Compilation cost.** Resource inference over every function in the domain adds compile time and memory. Section 12 measures it against a baseline, but nothing bounds it in advance.
- **Formal workload.** A Coq soundness proof of a resource calculus is large, and it must be written in the repository's own Coq development, since the project admits no external proof framework.
- **Model maintenance.** Each standard-library model must track the selected C++ mode and implementation (MSP-028); a stale model is a trust defect.
- **Two kinds of claim.** Users must tell a `PROVEN` result from a memory-safety result (MSP-040). Unless reports make the difference plain, the profile invites overclaiming.

## 15. Compatibility and remaining implementation choices

Compiler/build-level activation only (Option A) is selected, with `memory-safe` and `memory-safe-strict`. No source-level activation syntax, attribute, ownership modifier, borrow type or lifetime parameter is introduced. Existing `unsafe` syntax is reused. The five specification intrinsics in section 4.2, their initial grammar and contextual resolution are selected by this RFC. The certificate architecture, plain Coq foundation, sequential scope, strict trust policy and exceptional-flow dependency are normative decisions, not open questions.

The exact driver integration, permission representation, inference heuristics, certificate encoding, diagnostic identifiers and practical compilation-performance thresholds remain implementation choices subject to the normative requirements. Library model representation may vary but its trust classification may not. Existing contextual and contract grammar rules MUST be reconciled through the repository's RFC/versioning process before normative specification edits; unsupported conflicts MUST NOT be resolved by silently changing ordinary C++ meaning.

This RFC is accepted, and implementation of its entire normative scope targets C++L 1.3.0. What a release claims is set by the evidence and acceptance gates it has passed, not by a version assigned in advance (MSP-055, section 12). Every operation not yet supported is refused by name, and every requirement not yet met is listed in `STATUS.md`. Existing specified semantics are implemented rather than duplicated. Acceptance of the design does not establish implementation conformance.

## 16. References

- C++L: [`SPEC.md`](https://github.com/MattCCC/cppl/blob/main/docs/SPEC.md), especially section 12.10 and the memory/library annexes.
- C++L: [`TRUST.md`](https://github.com/MattCCC/cppl/blob/main/docs/TRUST.md), especially section 15 and correspondence/testing requirements.
- C++L: [`STATUS.md`](https://github.com/MattCCC/cppl/blob/main/docs/STATUS.md), memory model and C++ safety analysis status.
- Rust Reference: [Behavior considered undefined](https://doc.rust-lang.org/reference/behavior-considered-undefined.html).
- Rustonomicon: [Meet Safe and Unsafe](https://doc.rust-lang.org/nomicon/meet-safe-and-unsafe.html).
- C++ Core Guidelines: [Resource management](https://isocpp.github.io/CppCoreGuidelines/CppCoreGuidelines#S-resource).
- John C. Reynolds, _Separation Logic: A Logic for Shared Mutable Data Structures_, LICS 2002.
- John Boyland, _Checking Interference with Fractional Permissions_, SAS 2003.

## 17. Conclusion

C++L should make memory safety a checked property of an explicitly selected execution domain, not an assumption inferred from successful compilation. The language should retain native C++ semantics while making ownership, lifetime and access validity mechanically established wherever supported.

The intended result is a C++-compatible foundation for sequential memory safety, and a path toward the longer-term goal of memory safety comparable in scope to safe Rust, combined with C++L's existing ability to prove functional properties and erase proof machinery before execution. That claim must be earned by implementation coverage, soundness and transparent trust boundaries, not by the presence of new syntax.
