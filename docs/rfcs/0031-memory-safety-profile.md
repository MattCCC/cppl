# RFC 0031: Memory Safety Profile and Verified Resource Capabilities

- **Status:** Draft
- **Author:** Matt Czapliński
- **Target version:** Proposed for incremental delivery in a later 1.x minor release; no release is committed. C++L 1.2.0 implements none of it.
- **RFC number:** 0031
- **Affected documents:** `SPEC.md`, `TRUST.md`, `FOUNDATIONS.md`, `GRAMMAR.md` (specification-intrinsic review only), `COMPATIBILITY.md`, `ARCHITECTURE.md`, `DESIGN.md`, `STATUS.md`
- **Related work:** RFC 0014 (storage), RFC 0016 and RFC 0020 (related memory/bounds work), RFC 0022 (V1 verified subset)

## 1. Summary

C++L shall provide an opt-in memory safety profile in which accepted runtime code establishes memory safety through checked evidence, conservative resource analysis and explicit assurance boundaries.

The profile shall support ordinary C++ ownership, references, pointers, allocation, destruction, RAII and concurrency as their semantics become soundly verifiable. It shall combine automatic ownership and lifetime reasoning with C++L's existing Laws, contracts and proof machinery.

The objective is memory safety comparable in scope to safe Rust, without replacing the C++ object model, imposing Rust's exact borrowing restrictions, or introducing mandatory runtime proof machinery.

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

- Replacing C++ with Rust syntax, a new runtime or a garbage collector.
- Accepting every well-formed C++ program under the safety profile.
- Guaranteeing leak freedom, deadlock freedom, termination, functional correctness or absence of all undefined behavior solely from a memory-safety result.
- Treating arbitrary external code, annotations, sanitizers or successful tests as proof of memory safety.
- Changing the behavior of ordinary C++ outside an explicitly selected profile.

## 4. Normative proposal

The identifiers below are provisional RFC identifiers, to be reconciled with existing normative rule identifiers upon adoption. MUST, MUST NOT, SHOULD and MAY have their usual normative meanings in C++L.

### 4.1 Profile selection and compatibility

**[MSP-001]** The memory safety profile MUST be explicitly selectable at compilation/project scope. Translation-unit and module policies MUST have defined composition rules. A stricter enclosing policy MUST NOT be silently weakened by a local setting or imported artifact.

**[MSP-002]** Within the profile, every potentially evaluated runtime operation MUST be covered by checked safety semantics or a deliberately declared boundary. This includes implicit calls, compiler-generated special members, instantiated templates, callbacks and exceptional cleanup.

**[MSP-003]** Unsupported operations, missing evidence and inconclusive analysis MUST reject verification. A strict profile build MUST fail if its requested assurance cannot be established.

**[MSP-004]** Outside the profile, existing C++ and C++L behavior MUST remain unchanged. No new globally reserved identifier, object representation, calling convention or runtime ownership wrapper is required by this RFC.

**[MSP-005]** Safety checking SHOULD be automatic where possible. Functional correctness contracts and termination proofs MUST NOT be mandatory solely because the memory safety profile is selected. Existing explicit `verified` obligations remain in force.

#### Proposed activation design

Profile activation is exclusively a compiler/build configuration concern. The proposed driver interface is:

```sh
cppl --profile=memory-safe main.cpp
cppl --profile=memory-safe-strict main.cpp
```

| Profile              | Enforcement                                                                                                                                                 |
| -------------------- | ----------------------------------------------------------------------------------------------------------------------------------------------------------- |
| `memory-safe`        | Checked memory semantics by default; existing explicit unsafe boundaries are permitted and reported with their transitive effects and residual assumptions. |
| `memory-safe-strict` | Rejects any unresolved program-specific memory-safety dependency in the claimed checked domain, including unchecked reachable operations.                   |

The exact driver argument integration must be reconciled with the existing driver. The two policy meanings are proposed by this RFC. No source-level activation attribute, namespace modifier, pragma, new ownership keyword, borrow type or explicit lifetime parameter is introduced. Build systems must propagate the selected policy through all relevant compilation and link steps; a native compiler silently ignoring the policy is not a valid checked build.

Ordinary functions in the profile acquire memory-safety obligations without requiring `verified`. Explicit `verified` retains its existing semantics and additional obligations. Existing `unsafe` syntax is reused, subject to MSP-025 through MSP-027. Strict mode does not turn an unsafe annotation into evidence.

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

These intrinsics MUST NOT become globally reserved identifiers or runtime functions. Resource-sensitive contract clauses must use checked resource transfer semantics, not unrestricted Boolean conjunction or logical contraction. Observational facts must remain tied to the relevant resource state. Contract satisfaction must be established at call sites; annotations cannot manufacture evidence. An incremental release MAY defer unsupported intrinsics, but MUST reject their use rather than accept unchecked evidence. Full RFC conformance requires all five intrinsics.

#### Intrinsic checking and inference requirements

- `owns(p)` MUST denote resource-sensitive authority over the identified resource. Contract entry and exit MUST account for transfer, retention or consumption of that authority; copying a pointer or repeating a clause MUST NOT duplicate authority. Deallocation additionally requires the appropriate allocation identity, base, form and lifetime checks.
- `disjoint(p, n, q, m)` MUST establish non-overlap using checked storage identities and ranges. Extents MUST follow existing range capability conventions, including defined zero-length behavior and checked arithmetic. Distinct pointer values alone are insufficient.
- `alive(p)` MUST establish the applicable active object lifetime, including provenance and lifetime generation; it MUST NOT imply initialization or access permission.
- `aliases(p, q)` MUST establish designation of the same live object under the resolved pointer/reference semantics. It MUST NOT imply writable access or substitute for a range-overlap analysis.
- `borrows(result, source)` MUST establish the returned access path's dependency on the designated source resource, including storage identity, lifetime and applicable invalidation events. The dependency MUST be preserved across copies, reborrows, calls and exported summaries. It MUST NOT grant ownership, readability, writability or exclusivity. The second operand identifies the source resource through its supported access path, not necessarily the lifetime of a particular wrapper object. Moves, destruction and invalidation MUST follow the modeled C++ semantics rather than blanket lexical rules.

Routine ownership, aliasing and lifetime relationships MUST be inferred wherever the supported semantics establish them. Explicit clauses communicate or constrain evidence; they MUST NOT be required merely to repeat an already established fact. At interfaces, inferred summaries MAY communicate equivalent checked facts without handwritten annotations. If inference fails, the compiler MUST reject the operation unless adequate checked evidence or an allowed explicit trust boundary is provided.

### 4.3 Ownership, borrowing and aliasing

**[MSP-011]** The verifier MUST track authority to destroy objects and release allocations, independently from ordinary pointer copying. Release authority MUST NOT be duplicated, used after consumption or exercised while incompatible access obligations remain.

**[MSP-012]** Shared reads MAY coexist when their validity is stable. Conflicting accesses MUST be excluded through ownership, non-overlap, sequencing, synchronization or another sound checked argument.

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

### 4.7 Concurrency

**[MSP-029]** A concurrency-capable profile MUST establish freedom from C++ data races for its checked domain, accounting for conflicting accesses and lifetime transitions under the selected C++ memory model.

**[MSP-030]** Thread creation, capture, transfer, publication, joining and detachment MUST preserve resource and lifetime obligations. Thread-local state MUST NOT be treated as globally shareable without evidence.

**[MSP-031]** Mutex-protected invariants, atomic operations, memory orders and synchronization MUST be modeled according to their actual C++ semantics. Atomicity of one operation MUST NOT imply safety of surrounding non-atomic accesses.

**[MSP-032]** Unsupported concurrency MUST be rejected within an unconditional checked domain, including hidden concurrency through library calls. A sequential-only profile MUST NOT be advertised as providing general concurrent memory safety.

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

The global theorem should establish, by composition over execution, that every finite prefix of a checked execution is free from the modeled memory errors, conditional on the initial-state validity, selected semantics, correspondence and declared trusted assumptions. For concurrency the theorem must quantify over permitted executions under the selected C++ memory model, not only one interleaving.

**[MSP-035]** Resource checking MUST have a formal semantics and explicit TCB classification. The implementation MAY use a dedicated resource calculus, as already permitted by `TRUST.md` section 15. It MUST NOT weaken or bypass the existing logical kernel.

**[MSP-036]** Coq formalization MUST establish soundness of the resource inference rules, including composition, transfer, invalidation and interaction with logical evidence. Checker correctness and source-to-model correspondence MUST be addressed separately. Proving an abstract calculus sound is not proof that the production C++ checker implements it correctly.

**[MSP-037]** Automated inference and solvers MAY propose evidence. Acceptance MUST depend on sound checking, not solver confidence. Resource-dependent logical facts MUST remain scoped to valid resource states and versions; they MUST NOT become timeless facts through export, caching or ghost reasoning.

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

The borrow is used while the object is alive. Destruction follows ordinary RAII, including the exceptional allocation path.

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
verified const int* first(const std::vector<int>& v)
    expects (v.size() > 0)
    ensures (borrows(result, v) && readable(result))
{
    return v.data();
}
```

The contract exports both a checked storage dependency and a readable capability. Clearing the vector invalidates the element lifetime; a subsequent dereference of the returned pointer MUST be rejected. The borrow clause alone does not establish readability. An equivalent inferred summary SHOULD suffice for ordinary functions where no explicit contract is required.

### 6.8 Ownership consumption

```cpp
verified void destroy(int* p)
    expects (owns(p))
{
    delete p;
}
```

This example illustrates the proposed ownership vocabulary, not a sufficient universal `delete` contract. The call and body may be accepted only if the checker additionally establishes the correct allocation base, scalar deallocation form, applicable lifetime and destruction conditions. Otherwise stronger checked premises are necessary or verification MUST fail. Release authority is consumed and affected access evidence invalidated.

## 7. Assurance reporting

**[MSP-038]** Reports MUST distinguish at least the following semantic outcomes (names and encoding to be integrated into existing report schemas):

| Outcome                   | Meaning                                                                                                                  |
| ------------------------- | ------------------------------------------------------------------------------------------------------------------------ |
| Checked memory safety     | All required obligations for the declared domain are discharged, with no unresolved program-specific memory assumptions. |
| Conditional memory safety | Checked obligations depend on explicitly identified external contracts or trust assumptions.                             |
| Unchecked                 | No memory-safety guarantee is established for the affected execution domain.                                             |
| Rejected                  | Required evidence or semantic coverage is absent, invalid or inconclusive.                                               |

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
| `constexpr`         | The RFC states obligations for potentially evaluated runtime operations (MSP-002). How constant evaluation inside the domain is treated is not yet specified.                                               |
| Exceptions          | Exceptional outcomes and cleanup are in scope (MSP-019, MSP-020, MSP-022). C++L's exceptions model is `PARTIAL` today: unwinding into a verified continuation (`SPEC.md` K.2) is not modeled (`STATUS.md`). |
| FFI                 | Foreign callers of exported functions and native libraries are boundaries (MSP-027). C++L has no FFI contract checker yet (`STATUS.md`).                                                                    |

## 9. Trust impact

- A resource checker, and any flow analysis whose error could grant an invalid capability, is part of the end-to-end TCB for memory-safety claims (`TRUST.md` TCB-CAP-001), next to the existing memory-verifier entries TCB-MEM-001 to TCB-MEM-005. The logical kernel's trust is unchanged (MSP-035).
- A Coq proof that the resource calculus is sound (MSP-036) establishes the rules, not the production checker. The checker's correctness and its correspondence to C++ stay trusted until addressed separately, as the C++-to-proof translation is today.
- Standard-library models (MSP-028), `trusted` declarations and declared `unsafe` boundaries (MSP-025 to MSP-027) enter the trust closure a report lists (MSP-039). A conditional result is never promoted to an unconditional one.
- Whether resource decisions are emitted as certificates that a smaller checker rechecks, which would move the inference engine out of the TCB, is not yet decided; section 15 leaves the certificate encoding open.

## 10. Diagnostics

- A refusal names the operation, its location, the evidence or semantics that could not be established, and the rule it fails (MSP-003). A missing fact is never reported as an assumed one.
- Constructs the profile does not support are refused by name, as V1 refuses constructs outside its subset (RFC 0022), so a diagnostic distinguishes "not modeled" from "modeled and violated".
- Where it can, a rejected resource claim names the event that ended the evidence, such as the `reset` in section 6.2 or the `clear` in section 6.5.
- In `memory-safe-strict`, a failed build names each unresolved boundary and the dependency that reaches it (MSP-027).
- Diagnostic names and encodings follow the existing diagnostic and report schemas (MSP-038).

## 11. Implementation strategy

Work may proceed in parallel where semantic interfaces are agreed. Integration gates are dependency-ordered; no milestone requires an artificial version-number delay.

| Workstream               | Deliverable                                                                                                                                |
| ------------------------ | ------------------------------------------------------------------------------------------------------------------------------------------ |
| A. Policy and boundaries | Opt-in profile, coverage enforcement, call closure, strict trust policy and reporting.                                                     |
| B. Resource foundation   | Extend existing places/regions with lifetime identity, provenance, permissions, ownership and checked transitions; formalize rules in Coq. |
| C. Sequential memory     | References, pointer arithmetic, allocation, moves, construction, destruction, RAII and exceptional paths.                                  |
| D. Library coverage      | Extend existing library summaries for ownership, iterators, views, allocators and shared ownership.                                        |
| E. Cross-unit assurance  | Extend existing metadata/link validation for resource summaries, indirect calls, imported code and transitive trust.                       |
| F. Concurrency           | Thread transfer, synchronization invariants, atomics and race freedom.                                                                     |
| G. Validation            | Correspondence, negative testing, erasure, performance and formal soundness gates across all workstreams.                                  |

The first release may expose a deliberately restricted profile, provided unsupported features fail closed and the supported domain is documented. General Rust-comparable claims require completion of the relevant sequential and concurrency gates. No workstream may create a second independently authoritative storage model or proof engine.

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
- Conflicting thread accesses, lifetime races, missing synchronization, atomic ordering and thread escape.
- Erasure and observable-behavior equivalence, ABI checks within declared guarantees and ordinary C++ compatibility regressions.

Sanitizers and fuzzing SHOULD supplement these tests but MUST NOT substitute for evidence or formal checking. Mutation tests SHOULD demonstrate that disabling a required resource rule causes its corresponding negative fixtures to fail the test suite.

The release gate also requires:

1. No silent fallback from a strict requested assurance to unchecked execution.
2. Formal resource-rule soundness with explicit assumptions and documented checker/correspondence coverage.
3. Independently reviewed trust classification and resource invalidation paths.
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
- **Trust growth.** The resource checker and the library models add to the TCB of memory-safety claims (section 9).
- **Compilation cost.** Resource inference over every function in the domain adds compile time and memory. Section 12 measures it against a baseline, but nothing bounds it in advance.
- **Formal workload.** A Coq soundness proof of a resource calculus is large, and it must be written in the repository's own Coq development, since the project admits no external proof framework.
- **Model maintenance.** Each standard-library model must track the selected C++ mode and implementation (MSP-028); a stale model is a trust defect.
- **Two kinds of claim.** Users must tell a `PROVEN` result from a memory-safety result (MSP-040). Unless reports make the difference plain, the profile invites overclaiming.

## 15. Compatibility and unresolved decisions

This RFC proposes compiler/build-level activation only (Option A), with the two policy modes described in section 4.1. No source-level profile syntax or ownership modifiers are proposed. The exact driver integration and certificate encoding remain subject to review. All five specification intrinsics in section 4.2 are proposed design choices for this RFC; detailed formal rules and grammar integration remain subject to review. Existing contextual-word precedence MUST be preserved.

The permission representation, level of automatic inference, trusted standard-library model strategy and practical compilation-performance thresholds require design review. No unresolved choice permits weaker safety or an inflated assurance claim.

Delivery would start in a later 1.x minor release; no release is committed, and C++L 1.2.0 implements none of this RFC. Normative changes must follow the repository's RFC/versioning process. Existing specified semantics should be implemented rather than restated under conflicting rules; acceptance of this RFC should reconcile the new profile policy with the existing requirements before editing the frozen specification.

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

The intended result is a C++-compatible path to memory safety comparable in scope to safe Rust, combined with C++L's existing ability to prove functional properties and erase proof machinery before execution. That claim must be earned by implementation coverage, soundness and transparent trust boundaries, not by the presence of new syntax.
