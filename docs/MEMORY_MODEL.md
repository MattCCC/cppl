# C++ memory-model reference for C++L

A proof about `p[i]` depends on the object, the access rights and the history of writes.

May the program read this live object through `p`? Which write supplied
its value? Could an alias or another thread have changed it? Each question
has a separate obligation.

The selected C++ mode and target determine object layout, lifetime, access,
sequencing and concurrency. [SPEC.md](SPEC.md) defines the verification
obligations, especially [storage and effects](SPEC.md#1210-storage-memory-capabilities-and-effects)
and the [storage annex](SPEC.md#normative-annex-e--storage-lifetime-aliasing-and-effects).
This reference distinguishes ordinary verified code, the optional memory
safety profile and the requirements for concurrent code. See
[memory model status](STATUS.md#memory-model-status) for the supported subset.

## What a read refers to

| Concept | Meaning at the point of access |
| --- | --- |
| Region | The storage of a complete object or array allocation. A later allocation can reuse an address with a different identity. |
| Place | The particular storage designated by an expression, such as a member or an array element. Several expressions can designate one place. |
| Lifetime | The period during which a particular object exists in that storage. Replacing the object requires fresh evidence about its lifetime. |
| Version | The logical value of a place after a particular initialization or write. The same live object can have many versions. |
| Capability | Evidence that a particular access path permits a given operation over a given extent in the current state. |

These distinctions apply to locals, reference targets, temporaries, members,
elements and dynamic storage (VERIFIED-034 through VERIFIED-038, MEM-001
through MEM-007). A pointer value keeps its C++ meaning. Numerical address
equality, a cast, reference binding or a proof that a pointer is non-null
cannot establish the required access rights. A place is resolved to a value
before the [logical judgment](FORMAL_SEMANTICS.md#reading-a-judgment)
uses it. The model adds no object fields or pointer tags.

### Lifetime and initialization

1. **Acquire storage.** Account for size, alignment, allocation failure and
   the applicable release operation. Establish which objects, if any, the
   selected C++ operation brings into existence.
2. **Begin a lifetime.** Follow the applicable construction or implicit
   lifetime rules. Establish initialization for each value read. For example,
   an automatic scalar left indeterminate supplies no mathematical input to
   a proof. Padding supplies no additional value facts.
3. **Use the object.** Check the selected subobject, active union member,
   access type, alignment, provenance, extent, permissions and initialization
   as required by the operation. Forming a permitted one-past pointer still
   leaves no element there to read.
4. **End the lifetime.** Account for temporaries, cleanup on all scope exits
   and destruction during unwinding. Invalidate observations requiring the
   ended lifetime. For reuse, justify the designation of the replacement
   under the applicable C++ rules and establish its own validity.
5. **Release storage.** Check the matching allocation and deallocation
   forms. Release invalidates access through every pointer, reference or
   view that depended on the region.

A single C++ expression can perform several of these steps. For instance, a
constructor that throws can leave completed subobjects to destroy without
a successfully constructed complete object. A move can change the source.
The guarantees for both objects come from the selected operation. A view
into container storage also depends on the storage generation. Reallocation,
replacement or a move can invalidate it while the container variable is
still in scope (STORAGE-003 through STORAGE-008, CONTRACT-013, EXCEPT-001,
[standard library coverage](STATUS.md#standard-library-verification-status)).

## Access and bounds

For a pointer to `T`, counts are in elements of `T`. An omitted pointer
count means one. For a span, an omitted count covers the view's own elements.
The count of an empty range gives no information about the pointer, even
about nullness (VERIFIED-036, STDMODEL-016).

| Operation | Evidence required |
| --- | --- |
| Read `*p` | `readable(p)` covers a live, initialized object and permits this read. With `readable(p, n)` also establish `0 < n`. |
| Store through `*p` | `writable(p)` covers a live object and permits this write. A counted grant also needs `0 < n`. Establish the stored value's validity. |
| Read, then update | Establish the requirements of both operations. Write permission alone says nothing about the previous value. |
| Access `p[i]` | Establish the appropriate capability for this access and prove `0 ≤ i < extent`. Each nested array has its own bounds. |
| Pass a range to a verified callee | Match the required kind and actual pointer, and prove `0 ≤ required ≤ available` for that grant. |

A write through a pointer or span to `const T` cannot be justified by
`writable`. A read of element three under `readable(p, 5u)` does not
license writing it under `writable(p, 1u)`. The [reused extent tests](../tests/fixtures/negative/memory_capability_reused_extent.cpp)
exercise both directions, including a zero-length write capability.

For bounds and count comparisons, VERIFIED-047 compares the values as exact
mathematical integers, including across widths and signedness. Computing
the operands still follows the selected C++ arithmetic. Counts stated in
contracts or trusted Laws owe definedness and nonnegativity under their
premises even if unused. The [capability checker](TRUST.md#15-memory-capabilities)
identifies the grant. The proof kernel checks logical arithmetic obligations.
A successful comparison cannot create a grant.

### A nullable parameter

Under `expects (p == nullptr || writable(p))`, a branch establishing
`p != nullptr` makes the stated one-object permission available on that
route. The permission comes from the contract. Testing a different pointer,
taking the null route or merely decomposing `p` into null and non-null
cases cannot supply it. A guarded requirement can be passed on under the
same guard. It cannot satisfy an unconditional requirement on a path that
still admits null (VERIFIED-037, VERIFIED-046,
[accepted cases](../tests/e2e/nullable_capabilities.sh),
[rejected cases](../tests/negative/nullable_capabilities.sh)).

## Writes, aliases and calls

A read uses the current version of the resolved place. A write proves
permission and validity of the converted replacement, including every
applicable refinement, then establishes a fresh version. A fact about an
older version can still describe a saved value or `old(e)`. Using it for a
current read requires a justification that the value is preserved
(VERIFIED-025 through VERIFIED-033, REFINE-010, REFINE-022, REFINE-023).

For refined storage, a read can use the current version's declared
validity if validity held on entry and every write that could have supplied
the version was accounted for and required to preserve it. This avoids
charging membership twice. If a mutable alias escapes to code with
unmodeled effects, the type spelling alone cannot recover that validity
(REFINE-060 through REFINE-062).

Consider `constant_index_kept` in the
[memory capabilities fixture](../tests/fixtures/memory_capabilities.cpp).

```cpp
#include <cstddef>

verified unsigned constant_index_kept(unsigned* p, std::size_t n)
    expects (readable(p, n) && writable(p, n))
    ensures (result == 1u)
{
    if (2ul < n) {
        p[1] = 1u;
        p[2] = 5u;
        return p[1];
    }
    return 1u;
}
```

On the true route both indices are in range. The write to element two
preserves the version of element one because the two elements are disjoint.
On the other route the function reads no element.

The [rejected counterpart](../tests/fixtures/negative/memory_capability_constant_and_symbolic_index.cpp)
writes `p[j] = 5u` under the additional guard `j < n`. That guard proves the
bound. For `n = 3` and `j = 1` the write replaces the very value returned,
so the postcondition is false. STORAGE-010 distinguishes three cases.

| Relation between indices at the two selections of one array | Consequence |
| --- | --- |
| Proven equal | They designate the same place. Use its current version. |
| Proven unequal | A write to one element preserves facts about the other. |
| Neither established | No fact transfers between them. A write through either invalidates dependent observations of the other. |

Resolve each index at the version in use when the selection was made. A
reference bound to `a[i]` continues to designate its original element after
`i` changes, while a later evaluation of `a[i]` uses the new index.

### What survives a call

- A by-value parameter has separate storage for the parameter object.
  Following a pointer, reference member, iterator or view in that object can
  still reach caller storage. A `const` access path leaves other aliases
  free to mutate the object (STORAGE-011).
- Establish the callee's entry conditions, apply the checked effect summary,
  then use its normal postcondition on the resulting versions. Repeated
  actual arguments that designate one object share a post-state. An
  exceptional edge gets only the facts justified on that edge.
- Keep observations outside the affected storage when disjointness is
  established. Account for unions, bases and `[[no_unique_address]]`.
  Distinct names and type-based alias assumptions alone cannot justify
  preserving a fact.
- With no checked summary, account for every mutable region the call can
  reach, including through globals, escaped aliases, callbacks and dispatch.
  An `unsafe` block can invalidate facts. A permitted `trusted law` admitting
  a capability records an assumption and performs no runtime check.

These are the effect rules of VERIFIED-039 through VERIFIED-044 and
STORAGE-009. The [storage tests](../tests/fixtures/verified_storage.cpp)
include a copy kept across a later write and a call that restores a
refinement. The [negative tests](../tests/negative/verified_storage.sh)
exercise invalidation through possible aliases.

## Resource certificates and the memory safety profile

A proof of one function's contract and a memory safety claim for a build
have different scopes. The optional profile extends the storage model with
a resource state `R`. The following describes the [specified calculus](SPEC.md#327-resource-state-judgments-and-certificates)
(MEM-008 through MEM-023). The compiler currently certifies only a limited
subset of bodies.

A region is divided into scalar leaves in the selected layout. A union or
a run of adjacent bit-fields forming one memory location counts as one leaf.
A chunk covers a half-open interval of leaves at one lifetime generation
and records its contents version, object state and permission. Across all
frames the shares covering any leaf sum to at most one.

| Operation | Resource condition and effect |
| --- | --- |
| Read | A positive share of initialized leaves at the designated generation. |
| Write | Full permission on live leaves. The written leaves become initialized at a new contents version. |
| Begin or end a lifetime | Full permission. Beginning requires absent leaves. Ending makes live leaves absent and advances the generation. |
| Split or recombine | Conserve permission and respect the generation, state and version. These proof steps have no runtime effect. |
| Release | Match the linear release authority, region start and full chunk of absent leaves. Consume them. Access rights alone cannot release storage. |

Provenance records the region, generation, offset and array information.
A pointer can retain that information after its generation ends without
having any current permission. The [profile intrinsics](SPEC.md#328-resource-specification-intrinsics-and-resource-contracts)
`owns`, `alive`, `aliases`, `disjoint` and `borrows` have distinct roles in
resource contracts. In ordinary mode those names retain ordinary C++ lookup.

For each operation, the judgment of MEM-016 describes **every outgoing
edge**, including failure and exceptional exits. If the starting resource
state together with an untouched frame is valid and the premises hold,
the operation must be memory-defined and each actual successor must satisfy
its edge's premises and resources with the same frame. A call transfers the
required resources to the callee and returns the resources of the outcome
taken. The [checker](TRUST.md#151-the-resource-certificate-checker) derives
the rule from each operation, checks coverage and bindings and requires
evidence for the logical obligations. An unsupported operation, missing
edge or exhausted bound defeats the certificate.

### Reading a profile report

With no profile the ordinary verification rules apply. Under
`--cppl-profile=memory-safe` or `--cppl-profile=memory-safe-strict` the
driver accounts for the command's runtime-bearing definitions, dependencies
and link inputs. Strict policy refuses program-specific assumptions and
unchecked boundaries. The weakest component determines the build claim
(MEM-034 through MEM-046, MEM-053, MEM-054).

| Claim | Scope |
| --- | --- |
| Checked memory safety | Covered closed domain with only the stated baseline dependencies. |
| Conditional | Checked subject to identified dependencies, such as an open entry contract. |
| Unchecked | Some execution lacks a guarantee. |
| Rejected | Required evidence or coverage is missing or invalid. The command fails without emitting a build product, verification interface or trust report. |

The [driver's current coverage](../compiler/driver/src/resource_gate.cpp)
includes bounded standalone scalar bodies with automatic storage, branches
and supported local references and pointers. The examples above with
pointer parameters use ordinary verification. They exceed this standalone
profile subset. The [implementation record](STATUS.md#memory-model-status)
separates lowering, certificate checking, profile coverage and the open
formal soundness work. A resource verdict never promotes a logical status
or establishes general memory safety of C++ programs.

## Concurrency and observable access

Ordinary C++ threads, atomics and locks retain the selected C++ semantics.
A concurrent proof would need to account for every permitted interleaving,
conflicting accesses, data races, synchronization and the requested memory
orders (CONCUR-001 through CONCUR-003,
[exceptions and concurrency](SPEC.md#normative-annex-k--exceptions-concurrency-and-coroutines)).

For example, consider a producer that writes a payload and then stores
`true` to an atomic flag. A consumer reads the flag and then the payload.
With only relaxed operations on the flag, seeing `true` supplies no
synchronization for the payload. A proof using release and acquire would
also have to establish which store the load observes, the resulting
happens-before relation and the absence of other conflicting accesses.
The sequential version history alone cannot do this.

A lock invariant needs successful acquisition and restoration before
unlock. A volatile access is observable and repeated reads can differ.
Neither `const` nor `pure` establishes stability across threads. The
[current verifier](STATUS.md#concurrency-status) refuses uses of threads,
atomics and locks in verified bodies outside permitted boundaries. An atomic
operation inside `unsafe` supplies no proof fact. See the
[ordinary execution cases](../tests/e2e/concurrency.sh)
and [verification refusals](../tests/negative/concurrency.sh).
