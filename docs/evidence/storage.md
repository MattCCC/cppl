# Storage, capabilities and safety

[Implementation status](../STATUS.md#memory-model-status)

## Safety obligations

Run `ctest --test-dir build/dev -L '^cpp_safety$' --no-tests=error --output-on-failure`
after a development build. The label includes both accepted and rejected
programs, the Annex X matrix, the refused twins and the entry requests
described under [trusted memory propositions](boundaries.md#trusted-memory-propositions).

The verifier generates obligations at the operation in a verified body.
They cover signed overflow, division by zero, the least signed value divided
by `-1` and conversions a signed target cannot hold (RFC 0019,
[Machine arithmetic status](../STATUS.md#machine-arithmetic-status)).
Every modeled subscript of an array, capability region or standard
container requires `0 <= index < extent` (RFC 0014, RFC 0016, RFC 0020).
A span or element reference must still designate its original storage
generation. The underlying container must outlive the span. A reference local can also
designate tracked object storage or a lifetime-extended temporary.
Shifts owe the count, operand and signed
left-shift obligations of `ARITH-005`, `DEFINEDBEHAVIOR-004` and
`DEFINEDBEHAVIOR-005` in the language mode Clang compiles in (`ARITH-014`). A
read of a local declared without an initializer -- a scalar, or a member or
element of a struct or array, through a constant or a variable index -- is
proven to follow an assignment on every path that evaluates it
(`DEFINEDBEHAVIOR-010`, `STORAGE-004`), as described under [Refinement
status](../STATUS.md#refinement-status). Passing such a local by value, or by `const`
reference, is a read of it. Passed by mutable reference, it is a read too,
refused where the local is not shown assigned before the call, unless the
callee assigns that parameter for its caller: a verified function of the unit,
not a template or a member, whose definition assigns the parameter (an integer,
`bool` or enumeration) whole, before any other use of it, on every path by which
it returns. The callee's own verification then enters the parameter holding no
value and owes it assigned at each return, and the caller reads the local after
the call at the value the callee's contract states (`VERIFIED-041`,
`VERIFIED-033`; `TRUST.md` TCB-EFFECT-007; `e2e_out_parameters`,
`negative_out_parameters`). A callee that reads the parameter first, assigns it
on some paths or in an unsafe block, the local handed twice to one call, and a
local whose address is taken are refused at the call. Nullability reasoning
covers the pointer's Boolean nullness observation, explicit comparisons
to `nullptr`, guarded capabilities and literal null arguments in the
verified subset (DEFINEDBEHAVIOR-008, RFC 0035, [Memory model
status](../STATUS.md#memory-model-status)). A comparison alone grants no access.
Unverified code stays outside this analysis and an unmodeled cast is
refused in a verified body.

The following checks depend on Clang's identification of objects and
operations. The bridge tracks storage and access rights. The kernel checks
the resulting value and bounds propositions.

| Safety property | What the verifier checks | Regression coverage |
| --- | --- | --- |
| Signed arithmetic and division | Signed results must fit the promoted type. Division and remainder exclude a zero divisor and the signed minimum paired with `-1`. | `signed_arithmetic`, `compound_integer_types`, `quotient_bounds`, `unsigned_quotients` |
| Shifts | The count must be nonnegative and below the width of the promoted left operand. Signed shifts follow the selected C++ mode. | `e2e_shift_modes`, `bit_operations`, `bit_operations_adversarial`, `bit_bounds` |
| Bounds and nullability | Each access needs its own permission and bound. A guard selects the path where a conditional grant applies. Calls must satisfy the callee's count. | `nullable_capabilities`, `memory_capabilities`, `verified_calls`, `containers`, `e2e_trusted_assumptions` |
| Initialization | A read needs an assignment on every incoming path. A verified output parameter must be assigned before use and on every return. | `uninitialized_locals`, `out_parameters` |
| Lifetime and reference validity | An object reference follows its original storage. A returned reference must have a supported source. A view cannot survive invalidation. | `object_references`, `refined_references`, `reference_results`, `sequence_generations` |
| Pointer arithmetic and provenance | A direct offset uses its original array or pointer grant and version. A read or write at the end of the range fails. A grant on another pointer cannot authorize access. | `pointer_updates`, `memory_capabilities` |
| Aliasing | A possible alias loses its old observations on a write. Two spellings of the same element share a version. | `verified_storage`, `member_storage`, `pointer_updates` |
| Moves and destruction | The selected overload determines ownership transfer. Replacing the last strong owner expires observers. A destructor sees the state left by writes through references on each exit. | `standard_library`, `destructors`, `object_lifetimes` |
| Cast validity | Clang resolves the conversion. The bridge checks object identity and the dynamic type evidence required for supported downcasts. Removing qualifiers grants no write permission. | `downcasts`, `negative_casts`, `negative_subset_boundaries` |
| Data races | A function-local thread instance must stay confined. Calls in array initializers, implicit class destruction and escaping references prevent the confinement argument. | `static_storage`, `concurrency` |
| Unsupported operations | Each Annex X construct has a verified form and a refused twin. Additional boundary cases check the diagnostic and absence of native output. | `e2e_safety_subset`, `negative_subset_boundaries`, `negative_refused_twins` |

These checks do not establish synchronization between threads, provenance
after an integer round trip, or validity after arbitrary placement
construction. See [the trust boundaries](../TRUST.md) for TCB-CAP-006,
TCB-AGGREGATE-007, TCB-LIB-021 and TCB-CONCUR-002.

## Indirection and access rights

Pointer dereference resolves to a place and reads and writes through the common
machinery. `*p`, `*p = e`, `p->m` and `p[i]` all form a `Deref` place rooted in
the pointer and the version whose value they dereference, so `*p` before and
after a write to `p` are different places. A pointer parameter can have
a capability from its contract or from an explicit
[entry request](boundaries.md#trusted-memory-propositions) (TRUSTED-010).
The latter authorizes only the requested prefix in that body. A null test
alone supplies neither read nor write permission. Missing access rights
cause a diagnostic (VERIFIED-037, VERIFIED-043).
Under a capability with a count `n`, `*p` and `p->m` owe `0 < n` as
`p[i]` owes `i < n`. Built-in `*(p + i)` and `*(i + p)` select the same place
as `p[i]` for a named pointer or fixed array. The index must designate an
element even if forming the one-past pointer alone would be legal. Chained
offsets and pointers returned by calls remain unsupported. Reading requires
`readable` and writing requires `writable`; neither entails the other. Each
access owes its own: a place a read formed is written again only under
`writable`, one a write formed is read again only under `readable`, and after an
unsafe block no place formed before it is reached again at all. Where the two state
different counts, the later access owes the bound of its own.

A verified call owes the capabilities its callee's contract states, as it owes
the callee's precondition (`SPEC.md` VERIFIED-013, VERIFIED-043, `TRUST.md`
TCB-CAP-009). When forwarding a pointer parameter, the caller must hold
the requested kind of access on that parameter. A grant on a different
pointer cannot satisfy the call. A callee's local request propagates a
trust dependency to its callers and gives them no access of their own.
Where either side states an element count, the callee's count
instantiated at the call's arguments must be proved no larger than the caller's,
an ordinary obligation the kernel decides; an unstated count is one object, so a
caller holding `writable(q, m)` passes `writable(q)` on only where `1 <= m` is
proved. Before this check a caller with no capability at all was reported
proven; `negative_memory_capabilities` pins the refusals and matched pairs.

`readable` and `writable` are built-in specification propositions, not calls to
user functions, and they never become runtime calls. They are recognized
contextually, so ordinary C++ that already spells a function or variable
`readable` keeps its own meaning. Because a contract states one `expects`
clause, several capabilities are written joined by `&&`, and a capability may
be conjoined with ordinary predicates there too: the clause is read apart, the
capabilities on their channel and the predicates as preconditions, and a
caller owes both (`SPEC.md` STDMODEL-016). A capability combined any other way
is refused.

A capability never reaches the proof kernel. It is a property of the execution
state rather than a computable function of any value, so encoding it as a term
would need an uninterpreted constant and adding a proposition former for it
would put memory semantics inside the trusted kernel (RFC 0014 §10). Instead the
obligation layer carries capabilities as context hypotheses, structurally
separated: `vir::Capability` is deliberately not a node of `Expr`, so there is
no path from a capability to the kernel's proposition language. Capability
tracking is a correspondence-layer responsibility and carries a stated TCB delta
(`TRUST.md` 15); it adds no kernel rule, axiom or logical assumption.

## Bounds and aliasing

Bounds are the opposite case and are *proved*. A symbolic subscript forms a
symbolic element place and owes `index < extent`. Both sides are terms, so the
kernel checks it with the existing arithmetic rules. Two symbolic elements are
disjoint only when their indices are proved unequal: a write at `a[j]`
invalidates what was read at `a[i]` unless `i != j` is established, and a false
rejection is preferred to a stale fact. Refined elements owe their predicate at
every write, symbolic or not.

An element selected at a term is followed further than a scalar. `items[i].count`,
`table[i][j]` and `shelves[i].items[j].count` are read and written; `items[i]` is copied,
assigned, handed to a call and has member functions called on it; and the same holds of
`p[i]` under a capability with a count, and of an array inside the object a pointer
designates, as in `row->values[i]`. Each subscript owes its own bound. An index may itself
be an element selected at a term. A part of a refined pointee can be
written if the body has the capability and proves the predicate of the
resulting whole. A pointer alone gives no entry fact about its target.
The same update check applies through a reference to an array of refined
elements and a range variable. A term selecting a `std::array` element
through a pointer, a subscript on a pointer to arrays and an element of
static storage remain restricted (`e2e_selected_elements`,
`negative_selected_elements`, `refined_references.cpp` and its twin).

Identity is the separate question, with the opposite conservative answer, and it
is decided on the index term (`SPEC.md` STORAGE-010, `TRUST.md` TCB-ALIAS-006).
A place's path records that a step was symbolic, not which element it chose, so
two subscripts are one place only where the index terms are seen to be one term
read at one set of versions. `a[i]` and `a[j]` are therefore two places and
carry no fact between them, and an index reassigned between two accesses names
another element at the second. The comparison is structural and errs toward
difference: an index shape it does not decide gets its own place, which costs
precision and never soundness. One term, including a compound one such as
`a[i + 1]`, still names one place, so an element written is read back. Being two
places withholds a fact and does not make the storage disjoint, so a write at
either still invalidates the other, including an element selected at a constant.

Each subscript also owes the capability its own access needs, which is how a
region held only as `writable(p, n)` refuses a read of an element it just
wrote: `writable` does not entail `readable`, and writing an element first does
not earn it.

A symbolic element read now supplies the element type's refinement (`SPEC.md`
REFINE-060 to REFINE-062, `TRUST.md` TCB-REFINE-009). The value is unknown, but
it is unknown *within* the declared type: the array entered the modeled state
through an initializer that established validity for every element, and every
later write was modeled here and charged the same predicate, so the element's
current version holds a value of its type even though which element is
undecided. The predicate belongs to that version rather than to the storage, and
it is derived and not charged again — demanding it at the read would make the
body pay for one crossing twice. `a[i]` of a `Positive[3]` therefore proves
`result > 0`, and a refinement of a refinement supplies both predicates and no
third one.

The rule needs closed accounting for the writes that may reach the location, so
this implementation applies it only where it has that: a local array, entered
through an aggregate initializer, whose address it never let escape. Indirection
is not what disqualifies a location — the spec allows the rule to reach storage
behind an alias once the accounting is closed — but this implementation does not
close it there, so a pointee gets nothing, and a pointer to a refined type is
never itself the evidence. The escape test is deliberately stricter than the one
aliasing uses: the array-to-pointer decay a subscript performs on its own base is
not an escape, while a decay into a call argument or into pointer arithmetic is.
Only the pointee limit is observable today; storage a reference parameter
designates and a local whose address escapes describe bodies this implementation
already refuses for containing an unmodeled `&` or decay, so those conditions are
the contract for when those forms are modeled rather than gates that fire now.

A parameter passed by value owns a distinct parameter object, so its ordinary
contained subobjects are places of the callee and writing one is an ordinary
write (`SPEC.md` STORAGE-011). `s.x = 5; return s.x;` verifies, a sibling keeps
the value it arrived with without becoming known, a nested member is reached by a
longer path, and a refined member owes its predicate on the way in exactly as a
local's does. A write inside the parameter object does not reach the caller's
argument and does not reach another parameter.

Ownership stops at indirection, and this implementation stops well short of it:
a parameter whose type has a pointer or reference member is not tracked at all,
because such a member is not a modeled value type, so writing any member of such
a parameter is refused rather than treated as callee-owned. `*s.p` is therefore
never reached through this rule, and a fact about a pointee does not survive a
write through a pointer that may designate it. A parameter that may designate
caller storage gets none of this and is refused where it is written. A member
array of a by-value parameter is read at a term within the extent its type states,
whether or not anything wrote it.

The extent is a term rather than a count. A constant extent canonicalizes to a
literal, and the extent a capability states does not: `readable(a, n)` bounds a
region by a runtime value that no enumeration of elements can recover. A
subscript through a capability-held pointer therefore owes `index < n` against
that term, and the bound is proved the same way an array's is. The capability
and the bound stay on their separate channels: the capability permits reaching
the region, and the arithmetic decides which element was named.

A pointer capability without a count covers one object. A subscript on
that pointer owes `0 <= index < 1`, including for a member call or a write
following a read under a wider bound. A span without a count covers the
span's own elements, none for an empty one.
An index and an extent of different integer types, and a held and a required count,
are compared as exact integers, nonnegative and below (`SPEC.md` VERIFIED-047), so no
conversion changes a bound. A container subscript still states its bound on the index
converted to the size type (`SPEC.md` STDMODEL-012). A count stated in a contract owes
that it is defined, of its type and nonnegative on entry, whether the body uses it or not.
`e2e_nullable_capabilities`, `negative_verified_storage` and `negative_verified_calls`
exercise mixed widths and refuse indices and required counts that would fit only after truncation.

The obligation is generated wherever the index is a term, and the extent comes
from the array's resolved type rather than from whichever of its elements an
earlier access happened to form. A symbolic subscript into `const T (&a)[N]`
is therefore bounded without any prior `a[0]`, and a dependent extent states
the same obligation at each specialization's own substituted `N`: `i < 8` does
not bound an index into an array of 4.

Two routes reach an indexed array, and they answer different questions
(`ARCHITECTURE.md` 21). A C++ expression that denotes storage takes the Place
route, which owns capabilities, versions, writes and aliasing; a failure to
build that Place fails closed rather than falling back. An array already held
as a formal value takes the indexed observation of `FOUNDATIONS.md` 45, which
is read-only and has no version of its own. Both prove the same bound against
the same index term.

Observing an element establishes nothing about the index: the observation is
total, and `index < extent` is owed separately. An index Clang folds to a
constant outside the extent is refused as the decided out-of-bounds access it
is, rather than becoming an obligation that merely fails to prove. Indexed
observation admits neither injectivity nor extensionality, so equal elements
never prove equal indices or equal arrays.

A capability names the pointer whose storage it describes, `readable(p)`, as
`SPEC.md` 12.10 states it. RFC 0014 §12 writes the same capability over the
place, `readable(*p)`; that spelling is refused by name, because projecting it
as written would emit the dereference the capability exists to permit.

## Storage identity and arrays

Pointer values and proof-side `null`/`non_null` case analysis are `IMPLEMENTED`
and unaffected. Reference capture and returned aliases remain sequenced behind
the rest of the storage model (RFC 0014 §17).

Steps 1 to 7 of that model are implemented. A place is a root - a local, the
referent a by-reference parameter designates, or the pointee a pointer
designates - and a path of projections into it, so a member of a member is an
ordinary place rather than a special case.
`PlaceVersion` and `PlaceRef` are the only version and read nodes in the VIR;
there is no parallel local-only path. Every read resolves a place to its current
version through one mechanism, and every write - a declaration, an assignment, a
compound update, an increment, a member initialization, a write through a
reference - establishes a version through one mechanism, which is where the
refinement crossing is generated.

Aliasing is conservative and proved only from what Clang resolves: distinct
locals never share storage, and within one object paths that differ at some step
select different members. A write to an object reaches the members inside it and
a write to a member reaches the object it belongs to, because they are the same
storage at different granularity. Two by-reference parameters may designate one
object, so a write through either havocs the other. A dereference is the
conservative case: two dereferences of different pointers may always alias, and
a dereference may reach any local whose address the body takes, which Clang
resolves. A local whose address is never taken cannot be a pointee and is left
alone. No type-based argument is used: strict aliasing presupposes the
undefined-behavior freedom a proof has not established.

An array local is the same model: it is a record whose members are its elements,
so a constant index names a place and a write reaches exactly that element. A
variable index names a symbolic element place instead, which is not resolved to
any particular element: it owes its bound, its value is opaque, and it is never
concluded disjoint from a sibling. Only aggregate initialization, or a copy or
a move C++ defines memberwise of a whole value of the record's own type, or a
construction by a verified constructor, which states what it initialized, is
admitted for a tracked record, because any other constructor call or default
initialization would leave a tracked member holding a value the body cannot
state.

## Guarded capabilities

The mutation model is the storage model of `SPEC.md` 12.10 (RFC 0014): places,
versions and one write path that invalidates whatever may alias the storage
written, described under [Refinement status](../STATUS.md#refinement-status); member
functions and the container subset use it and add no mutation rule of their
own. The memory verifier is `PARTIAL`: memory capabilities over pointer and span
parameters, bounds at every modeled subscript and the container generations are
checked. Local smart pointers also track ownership transfers and expiration
on the normal continuation. General allocation and deallocation remain open.

Aliasing here concerns invalidation in the verified storage model
(VERIFIED-039, VERIFIED-040). A direct write, a loop iteration and a
callee's effects all invalidate observations of possibly overlapping
places, including observations through a `const` reference. Only established
disjointness preserves them. This gives no general proof of C++ type-based
access validity or pointer provenance. The positive and negative suites for
`verified_storage`, `verified_methods`, `member_storage` and `sequenced_calls`
cover writes through aliases, repeated actual arguments and index changes.

Capabilities under a null test are `IMPLEMENTED` (RFC 0035, `SPEC.md`
VERIFIED-046, `TRUST.md` TCB-EFFECT-009). Tests pair each of 64 combinations
of operation, precondition and comparison with access on the opposite route. A precondition stating `p == nullptr ||
writable(p)`, or `p != nullptr ==> writable(p)`, or either with `readable`,
holds the capability of `p` on the routes a comparison of `p` with `nullptr`
selects where it is not null: an `if` condition, alone, negated, or in a
conjunction or disjunction lowered route by route. A caller holding it may hand
the pointer to a callee stating it under the same test, and not to one owing it
whatever the pointer is (`e2e_nullable_capabilities`,
`negative_nullable_capabilities`). Refused by name: a write with no test, on
the null route or after a test of another pointer, the sized form, a test of
another pointer in the clause, and a trusted law admitting one.

For a literal `nullptr` passed by value, each guarded requirement generates
a proof of the actual argument's nullness. The call's other preconditions
still apply. `e2e_nullable_capabilities` checks the resulting eight call
preconditions in `null_arguments.cpp`, the runtime calls and the erased
program in three modes. `negative_verified_calls` rejects a null argument
to a strict callee and an unmet requirement on another argument. Reading
the pointee in a postcondition and converting a pointer implicitly in
`if (p)` remain outside the modeled subset.

The lifetime model is `PARTIAL`: the storage generations of the standard
container subset (see [Standard library verification
status](../STATUS.md#standard-library-verification-status)) end every view and element
reference of a container's storage where the storage may be reallocated,
replaced or moved, and a view is formed only over a container that outlives
it. The verifier also checks scoped destruction and access through live
local owners. It does not track arbitrary reuse of storage.

## Bit-fields

Bit-fields of the program's own structs and classes (CONSTRUCT-122,
DECLCOVER-011) are `IMPLEMENTED`. A bit-field of integer, `bool` or enumeration type
narrower than its type is verified as an integer of its width, which the core
has at every width from 1 to 64, so its storage needs no fact beside its type,
and no kernel rule, axiom or assumption is added. It is a place of its own, as
any scalar member is: a store to it leaves the bit-field beside it as it was.
Sharing a memory location with its neighbours matters only to concurrent
access, which a verified body does not perform (CONCUR-003). A read is its
storage widened to the declared type, which then promotes by the bit-field's
width as Clang records. Every store, by assignment, by aggregate or value
initialization, through a reference, a pointer, the implicit object or a name a
structured binding binds to it, owes that the bit-field holds the value, signed
or unsigned: C++ leaves the value of one
that does not to the implementation in every mode (C++20 [expr.ass],
[dcl.init]), and that is never relied on (ARITH-008). So a verified body may not
store 9 in a 3-bit bit-field and claim it holds 1, or 9; ordinary code may, and
the e2e test prints the 1 Clang stores. A full-width or padded field holds the values of its declared
type, including both values of a `bool` with padding. An unnamed bit-field is not a member and is
passed over, as C++ does. A `const` reference to a bit-field binds a temporary
holding its value. An increment, decrement or compound assignment computes at the type
the bit-field promotes to by its width and owes that the width holds the result
(ARITH-013). A C++20 literal default member initializer is checked against
the storage range for both aggregates and constructors. A refined bit-field
checks its predicate on the widened value at entry and on each write.
A value must satisfy both its predicate and the field's width.
Union storage, volatile access and nonliteral defaults are refused. Taking a bit-field's
address and binding a non-const reference to one are ill-formed C++ that Clang
refuses first (`TRUST.md` TCB-AGGREGATE-005, `e2e_bit_fields`,
`negative_bit_fields`, a refused twin, `negative_signed_arithmetic`).

## Memory safety profile

The resource calculus of the memory safety profile (RFC 0031 workstream B;
`SPEC.md` 32.7, MEM-008 to MEM-023) is `PROTOTYPE` in its checker and
`SPECIFIED` in its formal soundness as a whole: the Rocq development proves the
soundness of each rule's statement, of their composition and of a transcription
of the checking procedure, but not that the C++ checker decides as the
transcription does (below; `TRUST.md` TCB-RES-005). Its evidence
contract is in place: the
resource state (regions of leaves, chunks with dyadic permissions, object
states, lifetime generations and content versions, release authority,
provenance, extents, guarded resources), the modeled program a certificate is
checked against, the judgment's shapes, the certificate and the verdicts, in
`resource/include/cppl/resource`, with the same shapes stated in plain Coq in
`formal/rocq/Resource.v` and held to them by `architecture_formal_model`
(calculus `cppl-resource-0.4.0`). The independent checker
(`resource/include/cppl/resource/check.hpp`, `resource/src/check*.cpp`;
`TRUST.md` 15.1) implements every rule of MEM-017, the ghost steps of MEM-018,
calls against checked, imported and asserted summaries with the reviewed
library catalog (MEM-019), discharges by context or by kernel-proven evidence
(MEM-020), binding, coverage and bounds (MEM-021) and the three verdicts
(MEM-022); `unit_resource_check_test` checks RFC 0031 6.8's allocation and
deletion, a bound the evidence proves, a guarded write under its null test and
a call of a library model, each with its nearest refused twin. A certificate
is written as canonical text (`compiler/artifact/include/cppl/artifact/certificate.hpp`)
and `cppl-recheck <evidence> --resource <certificate>` checks it against the
evidence it binds, as the kernel rechecked it, and the reviewed library
models of the configuration its binding names (`unit_certificate_text_test`,
`e2e_resource_recheck`); `architecture_resource_boundary` holds the checker to
the kernel alone, and `architecture_resource_boundary_fixtures` shows it
refusing a foreign include by path or by bare name. The Coq checking procedure
itself decides the certificates of the memory-safety fixtures: a compile with
`CPPL_CAPTURE_RESOURCE` set records each certificate its checker decides, with
the evidence and the verdict, and `formal_resource_reference` (built where
`CPPL_BUILD_COQ_REPLAY` is on) gives the records to the reference resource
checker, the program extracted from `formal/rocq/ResourceReference.v`
(`resource/reference`), which runs `ResourceCheckProgram.check_program` with
the oracle of `ResourceEvidenceOracle.v` over the recorded evidence. The test
fails on a certificate the checker accepted and the procedure refuses, requires
the two written-out records of `tests/fixtures/resource_reference` to be
accepted and each of the fifteen of `tests/fixtures/negative/resource_reference`,
one change away from one of those, to be refused with the answer its name
states, and requires that recording changes neither the object, the evidence
nor the diagnostics of a compile. On Linux the 51 records of this revision's
fixtures (142 functions) are accepted by both. That is a check of those
certificates one by one, by the procedure the theorems are about; it is not a
proof that the checker decides as the procedure does, the records hold 17 of
the 23 operations and 7 of the 12 ghost steps and no stored leaf, and an
ordinary compile runs no reference checker (`TRUST.md` TCB-RES-005).
The model's conclusions for a record the procedure accepts are proven over the
values of the variables' types, which are all that proof evidence speaks of
(`ResourceEvidenceOracle.evidence_uses_typed`, `typed_closure_not_total`): an
execution of the recorded program that starts at arguments of their types, and
whose reads give values of the types they are read at, keeps every variable at a
value of its type (`ResourceTypedProgram.step_typed`) and reaches no operation
that is not memory-defined, where the imported summaries are met
(`ResourceReferenceSound.reference_accepts_defined`, with no hypothesis on the
evidence). What it assumes of a read is `TRUST.md` TCB-RES-010's.
`formal/rocq/ResourceTypedTest.v` shows by computation a program the procedure
accepts whose evidence holds at the values of the type and not beyond them, with
an execution the theorem speaks of, and a read that leaves its type. Not yet
met, and so not claimed: that the checker decides as the Coq checking procedure
does on every certificate (MSP-035, MSP-036, MSP-049, MEM-023;
`formal/rocq/Resource*.v` proves, as `TRUST.md` TCB-RES-005 states,
the soundness of the Coq statement of each operation's rule with the contents
of a version (MEM-062), of the ghost steps and of the guarded rule (MSP-056),
of a call's hand-over with its alternatives, of their composition over every
finite execution prefix, calls of checked functions included, that a checked
function meets its own summary, and that what the Coq checking procedure
accepts is derived by those rules); and certificate
production outside the standalone profile subset described below. The
certificate mutation tests (RFC 0031 section 12) are met for the certificates
`unit_certificate_mutation_test` starts from: certificates produced from
lowered bodies with branches, a loop, a local pointer and a reference,
pointer arithmetic in a local array, and an allocation in a `noexcept`
function, each in C++17, C++20, C++23 and C++26, and
hand-built ones for allocation and deletion, a bound proven by evidence, a
guarded write, calls of an asserted model, of a model that may throw and of
a function checked in the same document, and an asserted model of the
binding's configuration. Every single change to a node proof, an edge proof,
a discharge, an instantiation, a ghost step, a summary's origin, the binding
or an identity, and every truncation, respelling and oversized number of the
text, is rejected; a change that leaves the same certificate to the checker
is skipped and counted by name. That subset already relies
on the resource checker. Ordinary verification makes no profile claim.

A variable that keeps the old value of another has its type (MEM-020). The
checker compares the two for an assignment, a read and a call's result, and
`unit_resource_erasure_test` refuses each with a variable of another type.
Without that test a wrong certificate was accepted: the same unit test writes
one out in which a boolean keeps a byte that a branch found above one, has the
kernel prove that no boolean is above one, and shows the checker refuse the
write through a pointer that designates nothing, which that proof would have
covered. The Rocq procedure asks the same
(`ResourceCheckScope.same_type`, with a pair of programs for each operation in
`ResourceCheckScopeTest.v`), and `saved.disagreement` of
`tests/fixtures/negative/resource_reference` is such a certificate as a record.
The lowering gives the two variables one type, so no program that compiles
under the profile is affected.

A pointer stored in a leaf, and the storage it owns (MEM-070, MEM-071), are
rules of the checker and forms of the certificate text: a stored leaf holds
its leaf's chunk, is open with the pointer variable whose value it holds or
closed over the `n` leaves of a dynamic block it owns with their release
authority, and no step drops what it owns. `unit_resource_stored_test`
checks hand-built certificates of a pointer stored, closed, read, deleted and
given up, and of an owning box across its constructor's and destructor's
calls, and refuses by the checker's rules their nearest twins: the leaf given
up while it owns, the owned authority dropped, the stored pointer used once
closed, the pointer a leaf is open with assigned, a close over released
storage or by another form or stride, a destructor's requirement unmet, a box
ended without its destructor, a destructor that does not delete or deletes
twice, a summary holding a leaf open, a trusted boundary granting one, and
owned storage handed to a callee that need not keep it.
`unit_resource_stored_rules_test` puts each rule alone to the checker's own
derivation of a node and of an edge, from states written out by hand -- a
store, a stored read, the close, weaken and unhold steps, the forgetting of a
chunk and the dropping of an authority: what each accepts and leaves, every
condition it refuses and under which rule, the propositions it owes the
kernel, and the shape of a stored leaf a node may start from. A leaf is given
up only at a version whose contents no variable names (MEM-062): no rule gives
a holder such a version, so the test states one at a node no edge reaches, in
a certificate checked without the name, and the checker rejects it there, as
the model's executable check does.
`unit_resource_stored_properties_test` states what the rules are relied on
for, one property a test: the leaf is held by its stored leaf alone; it is
initialized and holds the value of the pointer stored; the value read
designates what the value stored does; storing and owning conserve whole
permission; ownership moves with the leaf through a summary; a leaf is null,
not null or either and opens accordingly; owned storage opens in a region
mentioned nowhere; it is released by the authority its leaf held; and one
block is owned by one leaf. Each has a checked certificate, the nearest
programs the rules refuse, and the checked certificate forged at one node's
input or one instantiation, which the checker rejects.
`unit_certificate_mutation_test` puts every mutant of both certificates to
the checker, each stored leaf of each input forged as well, and reads their
text back; `unit_certificate_text_test` reads every former of a stored leaf
back to the same bytes and refuses each spelling of one the writer would not
write. The Rocq development states these rules, proves them sound and checks
an owning class whose filling call may throw by computation (`TRUST.md`
TCB-RES-011). Not met, and so not claimed: that the C++ checker decides as
that procedure does (TCB-RES-005), and the production of these rules from
lowered bodies -- a class with a pointer member is refused by name (MEM-068).

The resource specification intrinsics and resource contracts of the profile
(RFC 0031 MSP-045, MSP-046, MSP-047, MSP-056; `SPEC.md` 32.8, MEM-024 to
MEM-033) are `SPECIFIED`: `owns`, `alive`, `aliases`, `disjoint` and `borrows`,
their recognition after ordinary lookup, the contract grammar, the guarded
nullable capability in the profile, contract transfer and the equivalence of
inferred and explicit contracts. The lowering of a resource contract into the
summary the calculus checks calls against, and of a call into its
instantiation from what the caller holds, is implemented in the obligations
layer (`compiler/obligations/include/cppl/obligations/resource_contract.hpp`;
`unit_resource_lowering_test`). It is a producer only: nothing calls it yet,
and a summary is what a contract states, never evidence that a body or a call
meets it. Refused by name there until the calculus has a form for them:
`owns(result)` of storage the precondition does not own; `alive` and
`aliases` in a postcondition; `disjoint` in a postcondition of the returned
pointer, or of two pointers the precondition does not put in one allocation;
and `disjoint` of two pointers each owned, which the calculus states only
within one region. Not yet complete: `writable` in a postcondition hands back
live objects of indeterminate value, and no clause hands back the whole of
initialized ones, `readable` being a share; a `borrows` source of reference
type; a call is instantiated only where the caller holds a chunk of exactly
each footprint required, an array's bounds spelled alike wherever the contract
names them twice, and an empty range only by an empty chunk; and a guarded
requirement met by a null argument is instantiated as the lowering proposes,
which the calculus's call rule does not yet state. Under
`--cppl-profile=` the front end reads each of the five as an intrinsic where
MEM-025 places one, an unqualified call of its arity in an `expects` or
`ensures` clause, and refuses by the rule it breaks one under any connective
but a top-level `&&`, under a quantifier, `old` or a C++ operator, and every
guarded form but `readable(p)` or `writable(p)` of the tested pointer
(`unit_resource_intrinsics_projection_test`). The bridge then refuses every
contract stating one by name, so no verdict rests on an intrinsic until a
certificate for it is produced and checked (MSP-055;
`negative_resource_intrinsics`, in C++17, C++20, C++23 and C++26). Outside the profile the five names are ordinary C++
and nothing changes. Before an intrinsic is refused for that reason, Clang's
ordinary lookup of its name where the clause stands is consulted, and its
operands are resolved (MEM-026, MEM-027). A call ordinary lookup also finds
is refused as ambiguous. Argument-dependent lookup is not made: a call with
an operand of a type that has an associated namespace or class is refused as
ambiguous wherever the unit declares a function of that name, which is
stricter than MEM-026. A call whose operands no intrinsic takes is refused by
name, and so is one that only an ordinary call could be: an ordinary call in
a contract under the profile is not checked yet, so the diagnostic says to
qualify it (`negative_resource_intrinsics`). Not yet met, and so not claimed: call-site satisfaction and every
verdict resting on an intrinsic, which wait on the compile producing a
certificate for a function with a contract (MSP-055).

## Profile checks and limitations

The memory safety profile's policy, runtime domain, closure and claim (RFC 0031
workstream A; `SPEC.md` 32.9, MEM-034 to MEM-046; MSP-001 to MSP-005, MSP-025
to MSP-027, MSP-038 to MSP-044, MSP-052 to MSP-054) are `PARTIAL`. In place and tested in C++17, C++20 and
C++23 (`unit_memory_safety_test`, `unit_driver_options_test`,
`e2e_memory_safety_profile`, with mutation rows `msp-*`):
`--cppl-profile=memory-safe` and `--cppl-profile=memory-safe-strict`, the
strongest of several governing; the runtime domain of every unit, read from the
program Clang compiles (`clang/src/runtime_domain.cpp`); the four outcomes,
aggregated so no part is promoted; open entry points; strict refusal of
declared unsafe functions, unsafe blocks, trusted laws, manually asserted
library models and imported contracts; refusal of link inputs, link options,
instrumentation options, response files and link-only commands; the report
section and JSON member with the versioned baseline; and an unchanged ordinary
build. Not yet met, and so not claimed:

- Coverage of a definition outside the standalone slice. The compile certifies a
  free function over by-value scalars with automatic scalar storage, references and
  pointers to its own locals, straight-line code and branches, up to 512 nodes, with
  no callee, contract, loop, exception or dynamic storage: it proves the obligations,
  writes and reads the certificate, and counts the function as covered only where the
  resource checker accepts it without an assumption (`compiler/driver/src/resource_gate.cpp`,
  MSP-048). This part is `PROTOTYPE`. Every other definition is refused by name as not modeled (MSP-002,
  MSP-003).
- Library model categories (MSP-053) are decided by the policy, but nothing yet
  classifies a call as (a), (b) or (c).
- Invalidation after unchecked execution (MSP-054) is recorded as a dependency
  of each definition reaching an unsafe block; the checker that invalidates the
  facts it could affect does not exist yet.
- The verification interface records the policy, claim, scope, baseline,
  definitions and dependencies of a profile compile (MEM-053), and an
  imported interface written under a weaker policy is refused (MEM-054). No
  definition is yet traced to the imported records it rests on, since a covered
  one makes no call; under `memory-safe-strict` a definition resting on one stays
  refused until a validated link binds it.
- A configuration file the driver reads, a forced include, a precompiled
  header or a module, a unit compiled as another language and a header
  compiled on its own are refused, since the closure does not read what they
  add.
- Link closure over bound libraries (MSP-043, RFC 0032 CLI-030): every link
  input and link option is refused until library evidence binds it.
- No release claim rests on the profile (MSP-055).
The library models of the memory safety profile (RFC 0031 workstream D;
`SPEC.md` Y.44, STDOBL-044 to STDOBL-063; `TRUST.md` 28.4) are `SPECIFIED`.
Their table is in place (`resource/models`, `unit_resource_models_test`): for
`std::unique_ptr` with `std::make_unique`, `std::vector`, `std::string`,
`std::span` and `std::array` with scalar elements and default policies, and
their contiguous iterators, each operation's effect on the storage its object
owns or views and on its operand's, its precondition and its exceptional
outcome, bound to the standard and the library release read from the compile's
macros (libstdc++ 11 to 16, libc++ 16 to 22 on its stable ABI), with every other
configuration, specialization and operation, `std::span` in C++17 included,
refused by name. Each row is made an asserted resource summary for one call
(`unit_resource_summaries_test`): containers' elements under a pin, storage
replaced into a fresh region, iterators valid only while their range is held
alive, a unique_ptr's object with its `delete` authority, with the identity a
producer asserts parsed back exactly and the checker's catalog
(`library_summaries`) holding only the binding's configuration. Under a
profile the driver reads each unit's configuration from the unit's own
preprocessed macros and the trust report states it, with its binding
component, or why no model applies there, by name
(`e2e_library_model_configuration`). Programs lowered by hand that call the
summaries are put to the resource checker with the catalog the binding
selects (`unit_resource_library_check_test`): RFC 0031 6.2 and 6.5 and a use
after each operation that may replace a vector's storage or end a unique_ptr's
object are refused by the checker's rules, by name, and the same programs with
the use first are checked, conditional on the asserted models they call.
`cppl-recheck --resource` hands the checker the same catalog
(`artifact::check_certificate`, which builds it with `artifact::library_catalog`
from the binding's configuration; `unit_certificate_text_test`, MSP-048). Not
yet met, and so not claimed: a producer that reads the key from Clang, with
the leaf counts of sequential memory lowering, and emits the summaries, so
that a C++ unit's own calls are checked so; shared ownership
(`shared_ptr`, `weak_ptr`), views, associative containers, and custom
allocators and deleters (MSP-028). No verdict rests on a library model yet.

## Modeled programs

The modeled program of a body (RFC 0031 workstream C2; `SPEC.md` 32.10, MEM-047
to MEM-052 and MEM-055; `TRUST.md` TCB-MEM-006) is `PARTIAL`. Under a memory safety
profile the Clang bridge lowers a function that is not a member, over integer,
enumeration and `bool` parameters, locals and results, to the operations of
the resource program: each automatic object's storage acquired, its object
begun and, on every path leaving its scope, ended and its storage released,
the last declared first; each read and write at the version its contents
hold; `if`, `while`, `do` and `for`, `break`, `continue` and `return`, with
`&&`, `||` and `!` as routes, join versions where routes meet and at every
loop head; and values as terms of the core's primitives
(`unit_resource_program_test`, in C++17, C++20, C++23 and C++26). Local lvalue
references and pointers to those objects are followed to the object each
designates, and an access through one is made to it (MEM-055). `&*p`, `&p[i]`,
`&a[i]` and a reference bound to `*p` or to an element owe what an access owes,
that an object is there: one `Member` node of one element at offset 0, which the
checker refuses where the pointer designates nothing, storage deleted or ended, or
the element one past an array's end; `&` of a named object owes nothing
(`unit_resource_hardening_test`, in C++17, C++20, C++23 and C++26). Every other form
is refused by name, among them pointer parameters other than MEM-059 admits, reference
parameters other than MEM-069 admits, pointer arithmetic and arrays other than MEM-057 admits, classes other than MEM-066 and MEM-067 admit, calls other than MEM-058 admits,
`new` and `delete` other than MEM-056 and MEM-064 admit, `switch`, `goto`, `try` and `throw`, a modification inside
an expression and flowing off the end of a function returning a value. Each
program is given a certificate by the producer in
`compiler/obligations/src/resource_certificate.cpp`, built through the
checker's own rules with the versions the lowering planned where routes meet,
and the resource checker accepts every memory-defined body of that subset as
`Checked` with no evidence obligation; it refuses a read of an object with no
value, a local released as if deleted, released twice, read after its end or
left unreleased (`unit_resource_certificate_test`, in C++17, C++20, C++23 and C++26).
The compile covers the functions of the standalone slice above by such a
certificate (MEM-037). A refusal of an access through a pointer whose
objects' lifetime ended, or whose storage was released, names where the access
stands and, where exactly one `End` or `Release` reaching it did that, where
that was (`TRUST.md` TCB-RES-007, `e2e_memory_safety_profile`); this text is
diagnostic and decides nothing. Not yet met, and so not
claimed: pointer parameters other than MEM-059 lowers from a verified contract, every pointer
use MEM-055 refuses, dynamic storage other than MEM-056 and MEM-064 admit, calls other than MEM-058
admits, classes other than MEM-066 and MEM-067 admit, construction and
destruction other than MEM-067 admits, RAII and moves, exceptional edges
other than an allocation's, loops that may begin another iteration whose end the
ordinary verification does not prove outright (MEM-060), and
every verdict (MSP-055).

A direct call of a function the unit defines, by its name, with scalar
arguments and result, standing as the whole of a local's initializer, of the
right operand of `=`, of a `return` operand or of an expression statement, is
one `Call` node naming its callee by USR (MEM-058). The compile certifies every
function of a unit in one document, each call instantiated from what the caller
holds and checked against the callee's own certificate. A function calling one
that is not covered is not covered, and names it. Recursion, direct or through
others, and a call of a callee that can exit by an exception are refused by
name, and so are calls through a pointer or reference to a function, of member
functions, overloaded operators and builtins, of functions the unit does not
define, and calls using a default argument or standing anywhere else
(`unit_resource_calls_test`, `e2e_memory_safety_profile`, in C++17, C++20,
C++23 and C++26). A function reserved to the implementation (MEM-052) -- one
with C language linkage, which may be a function of the C library whose meaning
the compiler may assume, or one declared in `std`, `stdN` or `posix` -- is
refused by name where it is defined and at every call; a function of the same
name in a namespace of the program's is lowered as any other
(`unit_resource_hardening_test`, `e2e_memory_safety_profile` with
`reserved_names.cpp`). So is, whatever its signature and linkage, a function at
global namespace scope, also through a linkage specification, an inline or an
unnamed namespace, whose name the C standard library declares (C17 clause 7,
and the names C23 adds to the headers C++26 incorporates; the table is
`clang/src/resource_reserved_names.cpp`), and a function whose name contains a
double underscore or begins with an underscore and an uppercase letter, or, at
global namespace scope, with an underscore ([extern.names], [lex.name]); an
enumerator of the global namespace so named is refused as a value. libclang
does not say which declarations Clang treats as library builtins, so the
refusal is by name. A member, a function of a named namespace of the
program's and a local of such a name are lowered (`unit_resource_hardening_test`,
`e2e_memory_safety_profile` with `reserved_library_names.cpp`). Still open: a
type, a variable and an enumerator read in a type's array bound or a `new[]`
bound with such a name are not refused, and a unit declaring a reserved name
leaves its other functions covered, although the program as a whole is
undefined. A function declared `noreturn`, whose return is undefined while the
program follows every function and call as returning, is refused where it is
defined and at every call, and so is a call of `main`, which a program may not
use (`unit_resource_hardening_test`, `e2e_memory_safety_profile` with
`noreturn_calls.cpp`). The definition is refused for what it is before the
admission of the erased runtime unit refuses it for carrying an attribute, so
the diagnostic says why; a member function, a constructor and a destructor
declared so are refused alike, and each call of one where it stands, the
destructor's where an object of its class is declared. A call is refused by
the declaration it found as well as by the definition and the first
declaration: GNU's attribute on a declaration that follows the definition
makes Clang compile the calls after it as never returning, and before this was
decided by the definition alone such a call was lowered as returning. An
attribute a macro of another file expands to is one libclang reads no tokens
of; a function with one is refused, defined or called, whatever the attribute
is, since it may be `noreturn` (`unit_resource_noreturn_test`,
`unit_resource_hardening_test` with `system/attributes.hpp`,
`e2e_memory_safety_profile` with `noreturn_members.cpp`). A function whose
certificate the producer cannot build,
whose obligations the kernel does not prove, or that the independent checker
names in its rejection is left out with that reason, its callers as calling it,
and the document checked again without them. Where the checker rejects a
document without naming a function, the functions are ordered each after its
callees and bisected over prefixes of that order for the first whose addition
makes the checker refuse, which is left out so; a document accepted at once is
the only one checked (`unit_resource_hardening_test`; `calls_isolated.cpp` in
`e2e_memory_safety_profile`). Where the document exceeds a serialization bound
or does not read back as written, no function of the unit is covered, each
naming that one refusal. That fails closed.
Given the summaries of their resource contracts by USR, the
lowering also models pointer parameters to scalars under unsized `readable` and
`writable`, guarded or not (MEM-059). Reads and writes through them, `&` of a
local, a local pointer, a pointer parameter or `nullptr` passed to them, and a
call on a route that meets another are `Checked`. The checker refuses a write
through a share, an access through a parameter no clause names, an access of a
guarded parameter no null test opened, a pointer passed after its object's
lifetime ended, a share passed where the whole is taken, one local passed for
two `writable` parameters, and a read of a local a `writable` call left
indeterminate (`unit_resource_contract_calls_test`). A guarded clause states
the in-object bound over its guard's ghosts, which a null argument binds to one
element at offset 0, so an access of a guarded parameter under its null test
is `Checked` too. A summary may give back less than it takes. A function that
takes an object `writable` and gives back only `readable` holds the whole of
it where it exits, and the certificate halves that permission on the edge into
each exit and gives up the other half, so what the postcondition states is
held and the rest is given up
(`compiler/obligations/src/resource_call_steps.cpp`, MEM-059). Its caller
holds the share afterwards: it reads the object, lends the share to a callee
that takes one and gives it back in turn. The checker refuses the function
where it never wrote the contents it gives back as initialized, and it refuses
the caller's write through the share, a second call that takes the whole, and
the return of a function whose local was passed, since the half given up is
gone and the local's lifetime cannot be ended
(`tests/fixtures/negative/resource_contract_calls`). A compile derives no such
summary, since it restates each unguarded capability, so the form arises only
where the summaries are given.

A profile compile derives those summaries from the verified contracts
(`compiler/driver/src/resource_contracts.cpp`): for each verified free function
with a pointer parameter or a capability, from the `readable` and `writable`
its `expects` states, only where the bridge's reading of the contract and the
verification's own state the same capabilities of the same parameters, counts
and null guards. Each unguarded capability is restated in the derived
postcondition, so a caller retains it; a guarded one is consumed. The erased
runtime definition of the same USR whose name stands at the verified
definition's place is lowered with them, and the gate certifies its program
only against the summary the driver derived, never the program's own claim
(`compiler/driver/src/resource_gate.cpp`, MEM-059). The body and its callers
are certified in one document, `Checked` with no assumption. A function with a
resource precondition is an open entry, so a modular or shared unit's claim is
`Conditional` naming it; in an executable whose every caller is checked it is
covered, and where an unsafe function of the unit may call it, it rests on
that function (`e2e_memory_safety_profile`, `unit_resource_contract_calls_test`,
fixtures `tests/fixtures/memory_safety/pointer_*.cpp`, in C++17, C++20, C++23
and C++26). Refused by name: a sized clause, `readable(p) && writable(p)` of
one parameter (MEM-029), a pointer to a type MEM-052 does not admit, a returned
pointer, a contract whose two readings differ, and a runtime definition of the
identity at another place. A function declared `verified` before it is defined,
or more than once, has a record for each declaration, each carrying the body
of the one definition it resolves to and naming that definition's place
(`clang/src/resource_statement.cpp`): it has the one summary where every
declaration states the same capabilities of that definition, and none where
they state others or name two places (TU-003; `unit_resource_program_test`,
`unit_resource_contracts_derive_test`, and `declared_first.cpp` with its
refused twin `declared_otherwise.cpp`). Not yet met, and so not claimed: no
contract form
gives a `writable` object back initialized, a guarded parameter with no
postcondition is consumed by its caller, a share is passed on only as the same
half, a summary's literal offsets are not folded by the checker, and a guarded
object opened on one route only does not meet its guarded state on another.

A local array of scalars with a constant extent, uninitialized or initialized by
a braced list, is one region of its elements (MEM-057). Subscripts, the array's
conversion to a pointer, `p + i`, `i + p`, `p - i`, `&a[i]` and `++`, `--`, `+=`
and `-=` of a local pointer are offsets of the region by the index as a
mathematical integer, and an access through one reads or writes one element. The
lowering follows the elements as runs of one state and version, so an element
written alone at a constant index is initialized alone, and the producer plans
each run as a chunk of its own; a write at any other index, the end of the
array's lifetime and a loop's head join the runs into one, indeterminate unless
every element is initialized. Every bound is owed by the checker and met by the
node's context or by a proof the kernel checks: a constant index, an index whose
type or arithmetic keeps it in range, and a walk of a local pointer within the
array are `Checked`; an index at or past the extent, a negative or wrapped index,
an index with no bound, an access one past the end, `&a[n]` of the element one
past the end (MEM-055; `address_past_end.cpp` in `e2e_memory_safety_profile`),
an offset beyond one past the end, a read of an element no route wrote and an access after the array's lifetime
are refused by the checker (`unit_resource_arrays_test`, in C++17, C++20, C++23
and C++26). An index bounded by a branch on an earlier read of the same
unchanged automatic object is `Checked`, both reads naming one value (MEM-062).
Multidimensional arrays, arrays of other elements, string-literal and designated
initializers, array parameters, references and pointers to arrays, references to
elements, `auto` from arrays, structured bindings, whole-array uses, pointer
differences and pointer comparisons are refused by name. The compile covers a
function so only through the admission of its erased runtime unit (MEM-037),
which also refuses shifts, enumerations and range-based `for` loops, other loops
being lowered as MEM-060 states; signed arithmetic, division and remainder are admitted under MEM-063. In a `verified` body the ordinary value
lowering decides first: it refuses a local pointer initialized by an array's
conversion or by `&` of an element, and an index outside the extent, so
`arrays.cpp` is covered and its twin `arrays_beyond.cpp` is refused before the
profile. In a function of the unit that is not `verified`, the resource checker
decides at compile level as in the unit test: `arrays_past_end.cpp`, a read one
past the end, is refused because the kernel cannot prove the bound it owes
(`e2e_memory_safety_profile`).

A local object of a trivial class, one with no base, virtual function,
constructor, destructor or assignment operator it declares, no default member
initializer, and only public members that are integers, `bool`, arrays of them
with a constant extent or such classes, is one region of its scalar members in
declaration order (MEM-066). It is acquired and begun whole as an array of one
element of all its leaves, so that `s.m`, `p->m`, `r.m` and `&s.m` are one
`Member` node at the member's leaf offset, which the checker bounds by the
object. Initialization by a braced list (members it does not name
value-initialized), by `{}` and by a copy of an object of the class reads and
writes each leaf; default-initialization leaves every leaf indeterminate; and
assignment of a whole object reads and writes member by member. The lowering
follows the members as runs, so a member written alone is initialized alone.
Aggregate, value- and default-initialization, copies, assignment, nested
classes, array members, accesses through a pointer to the object, a reference
and a pointer to a member, routes writing different members and every exit of
a scope are `Checked`; a read of a member never written, a copy or an
assignment from an object one of whose members was never written, an access
through a pointer to an object or a member whose scope ended and an access past
a member are refused by the checker (`unit_resource_objects_test`, in C++17,
C++20, C++23 and C++26). Padding and the object representation are not modeled,
so a copy owes every member initialized, which C++ does not. Unions, bit-fields,
other classes, class types under `volatile`, temporaries of class type and the
lifetime extension of one, parameters, arguments and results of class type,
arrays of class objects, `new` of a class, member function calls, brace elision
and designated initializers, and any use of a whole object other than those
above are refused by name. The compile covers such a function through the
admission of its erased runtime unit: `objects.cpp`, a `verified` body and
another each holding such objects, is covered, and its twins
`objects_unwritten.cpp` and `objects_dangling.cpp` are refused by the checker
(`e2e_memory_safety_profile`).

A class laid out so whose constructor or destructor is user-provided and
defined in the unit has its constructors and destructor lowered as functions of
their own (MEM-067), `this` their first pointer parameter, with summaries the
lowering derives from the class and the body: a constructor takes the storage
with no object alive, begins the object's leaves and gives back each at the
state its body leaves it in on every return; a destructor takes the object
initialized and ends it after its body. A local object of such a class is one
`Call` of its constructor with its storage, and one of its destructor where its
scope ends on every route, the exceptional edge of `new` among them, the last
constructed first, its storage then released; the summary each call is checked
against is the callee's own certificate's in the same document.
Mem-initializers in any written order, default member initializers, early
returns, members of any access, a class with a destructor and no constructor,
nested trivial members, loops and accesses through pointers and references are
`Checked`; a member the constructor left indeterminate read, an object
destroyed while not fully initialized, an access after an explicit destructor
call, a second destruction, a dangling pointer to a member, a constructor
reading a member it has not written, a summary its body does not meet, a
skipped destructor and a destructor run where no constructor ran are refused by
the checker (`unit_resource_destructors_test`, in C++17, C++20, C++23 and
C++26). Delegating constructors, constructors that may exit by an exception,
copies and moves of such objects, destructors that are virtual or may throw,
members of such a class type, default member initializers no user-provided
constructor uses and constructors or destructors whose summary the lowering is
not given are refused by name.

The compile lowers them too (MEM-067). Before its gate, it lowers every
constructor, destructor and non-static member function the erased runtime unit
defines outside a system header, given the summaries found so far, until no
more is found, so a caller is given its callee's summary whatever order they
are defined in. The summary is tied to its definition by the definition's USR
in the same erased unit, and the gate admits a program stating one only where
it states the exact form its rule derives; any other is refused before the
checker sees it (`unit_resource_member_functions_test`). A constructor or
destructor defined in the class, out of line, or `= default` out of line, the
last lowered as the implicit definition it is, is lowered; one defaulted or
deleted in the class, or implicit, is no runtime definition of the unit, and a
member of a class template specialization is refused by the class's layout
(MEM-066). A constructor's precondition is what C++ gives it, storage with no
object alive. A destructor's, every member initialized, exceeds what C++ owes,
so each destructor, and each member function, is an open entry: the profile is
`Conditional` and names it, unless the program is executable, where the entry
of every other function is checked and every use is a call the checker
decided. A refusal stays where it is decided: a refused constructor leaves
uncovered itself and each function constructing its class, each with its
reason, and nothing else. `object_lifetimes.cpp`, objects of such classes in
nested scopes with early returns, out-of-line and defaulted definitions and the
exceptional edge of `new` after a constructed object, is covered with each
destructor named as an open entry; `object_program.cpp`, executable, is
`Checked` and closed, and its twin `object_program_unsafe.cpp`, whose unsafe
function destroys an object, is `Unchecked`, the destructor conditional on it.
The twins `object_destroyed.cpp` (a use after an explicit destructor call, a
second destruction) are refused by the checker, `object_isolated.cpp` by a
refused constructor at its own level, and `object_unmodeled.cpp` (a copy by a
defaulted copy constructor, a temporary, `new` of a class, `goto` and `switch`
past an object) by name at the lowering (`e2e_memory_safety_profile`, in C++17,
C++20, C++23 and C++26). No admitted form leaves an object alive past its
scope: `goto`, `switch`, `longjmp` and `throw`, the routes C++ has around a
destructor, are refused by name.

A non-static member function of such a class is a function of its own whose
first pointer parameter is `this` (MEM-065). No contract form states a
capability of the implicit object, so its summary is derived in the one form
its `const` qualification fixes: a `const` member function takes a share of
the object initialized and gives it back as it was; any other takes the whole
object initialized and gives it back initialized at a version of its own. A
call through `.` or `->` on a whole object, a reference or a pointer to it is
one `Call` with the object's pointer, given the callee's summary. A getter, a
setter, a call chain through two objects, calls on `this` and on a constructed
object, a static member function and a `const` call through a pointer holding
a share are `Checked`; a call through a pointer to an object whose scope
ended, after an explicit destructor call, on an object whose read member was
never written, of a function that is not `const` on an object not all of whose
members are written or through a pointer holding a share, and a write to a
`mutable` member in a `const` one are refused by the checker
(`unit_resource_member_functions_test`). Virtual functions, classes with a
base, ref-qualified and `volatile` member functions, explicit object
parameters, overloaded operators, member function templates and members of
class templates, parameters other than scalars, calls through a pointer to
member function, lambdas, calls on a member subobject or an array element and
member functions that may exit by an exception are refused by name. A verified
member function has no program of the verified slice; the compile lowers its
erased runtime definition.

An lvalue reference parameter to a scalar or to a class MEM-066 or MEM-067
lays out is a pointer parameter that is never null, after `this` in a member
function (MEM-069). No contract form states a capability of a reference, so
its summary is derived in the one form its type fixes: of a scalar, the one
element at a ghost offset within ghost object bounds, as `readable(p)` states
it; of a class object, all its leaves at offset 0, as `this`. `const T&` takes
a share initialized and gives it back as it was; `T&` takes the whole object
initialized and gives it back initialized at a version of its own. This is
more than C++ requires: two `T&` designating one object, a `T&` and a
`const T&` designating one object, an out-parameter not initialized before
the call and a `T&` designating a member of the `this` a non-`const` member
function holds are refused by the checker though C++ defines them. A call
binds each argument to the object it designates: a local, a scalar member, an
array element at a literal index, `*p` of a local pointer or a dynamic
object, a local reference, or the caller's own reference parameter. Reads and
writes of locals, class objects by both forms, two relays, an array element,
a member, a dynamic object, a member function taking a reference, a reference
parameter bound to a local reference and one object for two `const T&` are
`Checked`; one object for two `T&` and for a `T&` and a `const T&`, an
argument whose lifetime ended or which was deleted, an argument not
initialized, `delete &r` and a destructor called through a reference are
refused by the checker (`unit_resource_references_test`). A read of the
scalar a function's own `T&` designates after passing it on to another `T&`,
and an access through a reference parameter in a loop, are `Checked`
(`unit_resource_loop_heads_test`). Rvalue and forwarding references,
references to arrays,
pointers, functions and volatile objects, reference results, temporaries
bound to a reference, constructors with a reference parameter, a function
with both a reference and a pointer parameter, a class argument that is a
subobject, an element of an array member and an element at an index that is
not a literal are refused by name. The compile derives each function's
summary from its erased runtime definition and its gate admits a program only
in that form; each external function with a reference parameter is an open
entry of a modular claim, which is at most `Conditional`, and in an
executable its coverage rests on each unsafe function of the unit; one of
internal linkage is no entry (`reference_calls.cpp`, `reference_misuses.cpp`,
`reference_unmodeled.cpp`, `reference_program.cpp` and
`reference_program_unsafe.cpp` in `e2e_memory_safety_profile`, in C++17,
C++20, C++23 and C++26).

Owning classes are not modeled (MEM-068): a pointer stored in an object has no
provenance in the resource calculus, a pointer read from storage designates
nothing, and no summary carries the storage a member owns with the object. A
class with a member of pointer, reference or pointer-to-member type -- a RAII
class allocating in its constructor and deleting in its destructor among them
-- is refused by name wherever it is met, and the same ownership held by a local
pointer is `Checked` (`unit_resource_destructors_test`). The extension the
calculus needs is not specified yet; no claim is made of an owning class.

`new` of a scalar into a local pointer, and `delete` of a local pointer, are
dynamic storage (MEM-056). `new` acquires a region of one leaf released by the
scalar `delete` form, makes the initializer's reads and begins the object; its
exceptional edge ends and releases every automatic object live there, the last
declared first, and unwinds, the contract gaining an exceptional outcome that
holds nothing, or terminates in a `noexcept` or `throw()` function.
`new (std::nothrow)` acquires its storage guarded by its pointer, and the object
begins where a null test of that pointer finds it not null; a null test is
`TestNull` with its two routes, in a condition or under `!`, `&&` or `||`.
`delete` ends the object its pointer designates and releases it, after a test
where the pointer may be null. A dynamic object the function still holds at its
exit, or the guarded resources of a pointer given another value, are dropped
explicitly by the certificate on the edge into that node. New, use and delete,
every initializer form, a `new` assigned over a pointer, deletion through a copy,
a loop that allocates and deletes, a non-throwing `new` under each spelling of
its test, a leak, and the exceptional path are `Checked`; a read or write after
`delete`, a `delete` twice or through a copy of a deleted pointer, the `delete`
of a local's address, a non-throwing `new` used without its test and a read of
`new int` before a write are refused by the checker (`unit_resource_dynamic_test`,
in C++17, C++20, C++23 and C++26). `new[]` and `delete[]` other than MEM-064 admits,
placement other than `std::nothrow`, class, cv-qualified and over-aligned types, a unit declaring its
own replaceable allocation or deallocation function -- at namespace scope, in a
linkage specification or as a friend -- or including a header that defines one
other than the library's non-allocating placement forms (checked against
libstdc++ and libc++ with and without `<new>`, `unit_resource_hardening_test`;
`dynamic_replaced.cpp` in `e2e_memory_safety_profile`), a computed
exception specification around a throwing `new`, a test of a pointer whose
object is guarded inside `&&` or `||` where the routes then differ, routes on
which different dynamic objects exist, and `new` or `delete` anywhere else are
refused by name. The compile covers a function so only through the admission of
its erased runtime unit (MEM-037), which also refuses the value-initializing
`new T()`. In a `verified` body the ordinary value lowering decides first and
admits `new` only as a confined owner of a scalar with a matching `delete`, so
a `verified` body that deletes twice, uses an object after `delete`, leaks it
or uses `new (std::nothrow)` is refused before the profile: `dynamic_value.cpp`
is covered, and its twin `dynamic_twice.cpp` is refused so
(`e2e_memory_safety_profile`). In a function of the unit that is not
`verified`, the resource checker decides at compile level what the admission
lets through, as in the unit test: `dynamic_released.cpp`, a plain function
deleting an object twice and one reading after `delete`, is refused by the
checker with MEM-013 (`e2e_memory_safety_profile`). A class's own allocation
and deallocation functions play no part, since a scalar's are looked up in the
global scope. A replacement of the library's allocation or deallocation
functions that another translation unit defines is assumed to behave as C++
requires (`TRUST.md` TCB-RES-002), and the reason of every function `Checked`
with dynamic storage names that assumption.

An array `new T[N]` of such a scalar into a local pointer, and `delete[]` of a
local pointer, compose the two rules above (MEM-064): one region of `N` leaves
of dynamic storage released by the array `delete[]` form, followed as an object
`new` made and its elements as a local array's runs. The bound is admitted only
as an integer, character or boolean literal, an enumerator, `sizeof` or
`alignof`, through parentheses and conversions, at least 1, or deduced from the
initializer with `[]`; `new T[N]`, `()`, `{}`, a braced list naming the first
elements (the rest value-initialized) and, from C++20, a parenthesized list are
admitted, with `::new` and `new (std::nothrow)` as for a scalar. The storage is
acquired with the exceptional edge of a scalar `new`, the initializers' reads
are made in order and the `N` objects begun together; accesses through the
pointer are MEM-057's offsets. `delete[] p`, and `delete p`, end every element
of the object the lowering knows `p` designates, through `p`, and release it by
their own form whatever `p` designates, so the checker and not the lowering
refuses what C++ leaves undefined. Made, written at constant indices and read,
value-initialized, partly listed, deduced, of `bool`, `char` and an enumeration
with bounds an enumerator and `sizeof` give, walked with `p + i`, `&p[i]` and a
stepped pointer, one past the end formed, deleted through a copy, through `q - 1`
of `q = p + 1` and through `p + 1 - 1` (the offset proven zero by the kernel),
`delete[]` of a null pointer, routes writing different elements, a loop making
and deleting an array, the non-throwing form under its test and untested before
`delete[]`, a `noexcept` function, the exceptional path with locals live and a
leak are `Checked`, and a certificate from which the leak's drops are taken is
rejected (`unit_resource_dynamic_arrays_test`, in C++17, C++20, C++23 and C++26,
the parenthesized list from C++20). Refused by the checker in the unit test:
`delete` of an array and `delete[]` of a scalar `new` and of a local array by the
release form (MEM-012); `delete[]` of `p + 1` or of `&p[1]` by the offset the end
and the release owe zero (MEM-020); `delete[]` twice, and a read or write after
it through the pointer, a copy or a pointer to an element (MEM-013); `p[2]` of
two elements read or written, and `p[-1]` (MEM-020); a read of an element never
written (MEM-011); and a non-throwing array read before its test (MEM-013).
Refused by name in the lowering (MEM-064): a bound that is anything else, such
as a parameter or `1 + 1`, since its leaf count would be a term `Begin` and
`End` cannot state; a bound of zero; more than 2^20 elements; a type named by an
alias of an array type or by a template specialization with no `[` outside its
template arguments, spelled with a builtin type transformation, with an
initializer or with none (where Clang gives the expression no source extent,
its tokens from its location to its last operand are read to name the form,
never to admit it), each refused for its spelling (`unit_resource_hardening_test`,
`e2e_memory_safety_profile` with `dynamic_array_spellings.cpp`), or, in a source
whose macros are not yet replaced, spelled by a macro that expands to an array
bound or another expression (`unit_resource_hardening_test`; a compile lowers
the preprocessed unit, so an array type, a bound and a scalar type a macro
writes are covered there); a parenthesized type-id; cv-qualified
elements; placement other than `std::nothrow`; a non-throwing array whose
initializer reads; a braced element. Refused by name under MEM-056: a unit
declaring `operator new[]` or `operator delete[]`, `new[]` other than as the
whole initializer or assigned value of a local pointer, and `delete[]` on one
route only (routes on which different dynamic objects exist); `new T[n][3]` is
refused where its pointer to an array is declared (MEM-055). Over-aligned
scalar elements cannot be written: Clang rejects an array whose element size is
not a multiple of its alignment. At compile level, in a function of the unit
that is not `verified`, the resource checker decides as in the unit test:
`dynamic_array.cpp` is covered, `dynamic_array_mismatch.cpp`, which deletes it
by `delete`, is refused with MEM-012, and `dynamic_array_beyond.cpp`, a read
past its end, because the kernel cannot prove the bound it owes
(`e2e_memory_safety_profile`, in C++17, C++20, C++23 and C++26). A `verified`
body holding `new[]` is refused by the ordinary value lowering first (SPEC.md
CONSTRUCT-075). The assumption on a replacement allocation function that
another translation unit defines covers `operator new[]` and `operator delete[]`
as well (`TRUST.md` TCB-RES-002).

A loop's head is one node of the program, and the state the certificate states
there is the loop resource invariant (MEM-060): the entry edge and every back
edge must reach it by their ghost steps, and the body is proven from it. The
lowering plans it from the loop's entry, with join versions and an array's
elements as one run. The end of an iteration must reach the head with the same
objects live and every pointer designating the same object, or the body is
refused by name; a dynamic object the head holds and an iteration deleted is
left to the checker, which refuses the back edge that arrives without it. A
counting loop, reads and writes through a local pointer or reference, nested
loops, `break` and `continue`, `do`, objects begun and ended in every iteration,
`new` and `delete` within one iteration, a dynamic object held across
iterations, and an array written at an index its arithmetic bounds are `Checked`;
an object deleted in the body and read, deleted again or read at the head by a
later iteration, an object initialized only in the body and read after the loop,
and elements initialized one per iteration and read after the loop are refused
by the checker (`unit_resource_loops_test`, in C++17, C++20, C++23 and C++26).
Elements whose state changes one per iteration are stated at the head for one
form, a counted fill (MEM-061): a counter starting at an integer constant `S`,
tested `i < E` against a constant, stepped by one, whose body writes `a[i]` on
every route to the back edge. The head holds `[S, c)` initialized and `[c, N)`
as on entry, `c` the counter's head version, with term bounds; the entry brings
`[S, S)` by a `Forget` of a chunk of no element (MEM-018), the back edge brings
`[S, c' + 1)` rebased by a proven equality, and the loop's exit holds `[S, E)`
initialized (`resource_advances.cpp`, `resource_ranges.cpp`). Every other loop
plans an array's elements at the head as one run, and the checker refuses a
fill that skips an element on a route, starts past an element read later,
writes `a[i + 1]` or steps by two (`unit_resource_advances_test`). A back edge
that does not bring a fact of the head's context gives up that fact only, so a
precondition of a reference parameter, a contracted pointer or `this` stays at
the head (`unit_resource_loop_heads_test`). A range-based `for`, a condition
variable, a jump into a loop, a pointer designating another object or element
at a back edge, and an object `new` made in one iteration that the head does not
hold are refused by name. C++ makes a loop that never ends undefined unless it
performs I/O, volatile access or synchronization ([intro.progress]; C++26
excepts trivial infinite loops, which call `std::this_thread::yield`). A compile
covers a function whose program has a cycle only where the ordinary
verification proves that every loop statement of its definition ends (MEM-060):
the function is verified and owes no precondition, refined parameter, object
premise or capability; its claim is proven outright, resting on no trusted
law, unsafe code, imported, library-modeled or runtime-checked contract,
floating environment or vacuity, and so is every contract it was proven
through; every obligation of its verification is `PROVEN` with no premise; and
every loop statement, nested ones included, states a `decreases` measure whose
descent the kernel proved. The proof is tied to the runtime definition by USR,
by the place of the name of the definition whose body was verified and by the
presumed position of each loop statement, which erasure keeps (ERASE-018). A
function declared `verified` before its definition is verified with that
definition's body, so the place is the definition's whichever declaration is
read, and records of one identity whose bodies stand at two places establish
nothing; a definition with internal linkage, whose USR names the file
compiled, a loop written in a macro's expansion and two loop statements at one
position are refused by name (`compiler/driver/src/termination_evidence.cpp`,
`clang/src/resource_loops.cpp`; `unit_termination_evidence_test`,
`unit_resource_termination_test`, `e2e_memory_safety_profile` with the
`loop_*.cpp` fixtures of `tests/fixtures/memory_safety`, in C++17, C++20, C++23
and C++26). Such a verdict stays `Checked`, and its reason names the loops
whose termination it relies on (`TRUST.md` TCB-RES-009). Every other loop that
may begin another iteration is refused by name at its head. A signed counter's
increment below its loop's bound is proven defined (MEM-063), the head naming
the counter's contents (MEM-061, `loop_signed.cpp`); one whose definedness
rests on a relation the producer does not propose is not (`loop_relation.cpp`),
and a range-based `for` is refused as above. Recursion is not a loop statement, and no termination proof of a
recursive call reaches coverage. A measure the certificate states and the
resource checker checks itself would remove the reliance on the ordinary
verification's model and is not part of this.

The program names the contents of a version by a logical variable where one
leaf of an automatic scalar object is stored by `=`, an initializer or a
parameter's argument, assigning the variable the value just before the store
(MEM-062). A read at a named version yields the variable: the checker derives
that equality and the certificate only cites it. So a subscript bounded by a
test of the same unchanged object, a value written and then used as a bound,
and a bound that survives a write to another object are `Checked`; the same
object written between the test and the use, directly, through a pointer or a
reference, on one route of a meet or around a loop, and a bound on one object
used for another are refused by the checker (`unit_resource_contents_test`, in
C++17, C++20, C++23 and C++26). No version a call is given or gives back, no
version a contract or trusted boundary grants, and nothing an array element or a
dynamic object stores is named, and a join version only as below; what a
compound assignment, an increment or a decrement stores is named by the
operation over the operands' values (MEM-063). A forged equality or an edited
name is rejected (`unit_certificate_mutation_test`). The producer gives a meet
the context members every route into it brings, and a loop head those its back
edges bring too, so a fact established before routes part survives where they
meet. The Rocq development states MEM-062 and proves that a read at a named
version yields the naming variable's value and that every rule, ghost step,
arrival and call keeps the contents (`TRUST.md` TCB-RES-005, MEM-023).

What `=`, a compound assignment, an increment or a decrement stores in a scalar
member of an automatic class object is named as well (MEM-062, MEM-066): the
lowering makes the member a run of its own at the write, whatever its run held,
since named contents are stored in one leaf, and the checker's rules are as
they were. So a division by a member that a test of the same member bounds, by
a member holding a value written, after a compound assignment, with another
member written in between, through a local pointer to the object, by a member
of a member of class type, by a member that no route into a meet wrote since,
and by a member written in the body of the loop that divides by it is
`Checked`; a member written between the test and the
use, a test of one member or object and a division by another, an element of
an array member, a member only an initialization wrote, a member routes that
wrote it meet with, and a member written before the loop whose body divides by
it are refused, the definedness owed being proven by nothing
(`unit_resource_contents_test`, in C++17, C++20, C++23 and C++26;
the refused programs are written out in
`tests/fixtures/negative/resource_member_contents/unnamed.cpp`). A member of a
constructed object (MEM-067) is followed in the same way, with a destructor to
call where its scope ends or without (`unit_resource_member_functions_test`).
The rest are limits of the lowering and not of the calculus, each refused
because the definedness owed is not proven, never accepted: nothing an
initialization, a constructor or a copy of the object stores in a member is
named (`constructed.cpp` beside it); nor is a member of an object that is not
automatic, the one `this` designates among them (`of_this.cpp`); a member has
a version nothing names where routes arrive with different versions of it and
at every loop head; and no member of an object that is live where a call is
given a pointer is named, as no scalar object's contents are
(`across_call.cpp`, `unit_resource_contract_calls_test`). A compile covers
such functions through the admission of its erased runtime unit:
`member_values.cpp`, four functions that are not `verified` each dividing by a
member an assignment wrote, is covered, and in its twin
`member_values_unknown.cpp` each function is refused by the rule and the
division whose definedness is not proven (`e2e_memory_safety_profile`); the
certificates the covered unit's compile records are accepted by the reference
checker of TCB-RES-005 as well (`formal_resource_reference`).

Where routes meet with different named versions of an automatic scalar object,
and at every loop head, the join version is named as well (MEM-061, MEM-062):
each route assigns the join's variable the variable naming the version it
arrives with, by an `Assign` just before the meet, and its edge revises the
chunk to the join version, which owes the two equal. The checker refuses that
revision where the arriving version is unnamed or of another type, a write, a
beginning or an end establishes the join version, or another chunk holds it
(`resource/src/check_joins.cpp`); no operation or ghost step is added. The
producer keeps at a meet what every route brings and, with the kernel as its
oracle, proposes facts of the meet's variables -- the bounds and equalities the
routes give, made one-sided, the loop's condition made non-strict, and the
order, equality and sum of two of them, at most 48 -- keeping those every route
entails and producing the certificate again without one a back edge does not
entail (`compiler/obligations/src/resource_invariants.cpp`), so what a head
keeps is an invariant of its loop. The candidates and their choice are
untrusted: each fact kept is owed by every route that does not hold it as it
is, and proven by the kernel. Counted loops over arrays whose counters are
unsigned or signed and stepped by `++`, `+= 1u` or `i = i + 1`, a count down to
zero, two counters in step or in opposite directions, a sum over an initialized
array, nested loops with a two-index computation, a meet after an `if` with no
`else`, and a `while` bounded by a parameter tested before it are `Checked`; a
bound off by one, a counter the body writes too, a second counter stepped by a
parameter, an element written one past the counter, a signed counter that
overflows, a fact true at the entry that the back edge breaks and a relation no
candidate states are refused by the checker, and the compile's reason names the
loop, the fact its head did not keep and the route that did not bring it
(`unit_resource_invariants_test`, `e2e_memory_safety_profile`, in C++17, C++20,
C++23 and C++26). A forged witness, a head fact a route does not entail, a
variable naming two versions and a revision across a write are rejected
(`unit_certificate_mutation_test`). The invariants a verified loop states are
not candidates yet, and elements initialized one per iteration are not stated
at a head.

Before each signed `+`, `-`, `*` and unary `-`, each `/` and `%`, each
integral conversion to a signed type, each increment, decrement and compound
assignment the lowering admits, the program has a `require` node of the
condition C++ places on the operation (MEM-017, MEM-063): the exact result
within the type, a divisor other than zero and no quotient of the least value
by `-1`, the converted value within the target type. The checker owes it where
it stands and adds it to the context after it; the kernel proves it from what
the body established, and a read or parameter variable ranges over the values
of its object's type, so `unsigned char` operands promoted to `int` are bounded
by their type. Bounded arithmetic, a division by a tested divisor, `++`, `--`
and `+=` under a bound and the narrowing of a bounded value are covered; the
same arithmetic unbounded, a bound on another variable or before a write, an
untested divisor, the least value divided by `-1`, a bound on one route of a
meet and an increment past the bound are refused, the reason naming MEM-063 and
the operation (`unit_resource_definedness_test`, in C++17, C++20, C++23 and
C++26; a dropped proof, a weakened, swapped or other proposition and a removed
requirement are rejected, `unit_certificate_mutation_test`). Unsigned
arithmetic wraps and owes nothing. Shifts, bitwise operators, floating point,
an increment of a type C++ promotes before it adds and a compound assignment to
`bool` or an enumeration are refused by name. The conditions are the lowering's
own and rest on nothing the ordinary verification proves; the Rocq development
states `require` (`TRUST.md` TCB-RES-005) but not the typing of a read's value
(TCB-RES-010, MEM-023).

The exact formal memory calculus is not yet frozen.

## Annex X and refused programs

The constructs a verified body may use are listed, one row for each construct
of `SPEC.md` Annex X, in `tests/fixtures/subset/manifest.tsv`, and
`e2e_safety_subset` checks every row on every run (RFC 0022). All 151
constructs have verified forms. Each positive fixture must prove its
contract with zero unresolved obligations, link and run. Its twin must fail
with the specified diagnostic and leave no object file.

Coverage includes string literal lengths, array decay at a subscript,
constant static storage, known reference casts and type identities.
An immutable local pointer initialized by function decay or address-of can
call an internal function with integer arguments and result. Its call owes
the target's precondition and any recursive descent. A const reference cast
can read the same nonvolatile integer object. An immediate read from a
temporary POD union can select its positionally initialized first field.
An empty volatile assembly template with a single integer register input
still requires the input expression to have defined behavior. The negative
twin leaves a divisor unconstrained.

For [scalar lifetimes](../rfcs/0041-annex-x-lifetimes.md), a single
confined owner can allocate, update, read and release an integer. Placement
construction can replace an automatic scalar of the same type. The checks
exclude escaping aliases, array deletion and reads of the expired object.

The [coroutine model](../rfcs/0042-coroutine-protocol.md) checks the selected
promise and awaiter methods. It keeps the return object separate from
the operands of `co_yield` and `co_return`. Both operands owe ordinary
definedness obligations. A handle cannot remain suspended or escape.

The [module tests](../rfcs/0043-named-module-contracts.md) export declarations
whose verified definitions follow at namespace scope. Ordinary importers
run the two interfaces. A verified importer proves a call against an
object-bound contract. The report must record the dependency, and omitting
the verification interface while retaining the Clang module must fail.

The [additional boundaries](../../tests/fixtures/subset/boundaries.tsv) keep
the original negative cases for these rows and check further limits such
as an inactive union field, a mutable function pointer and a cast between
integer types. Two original module inputs now verify their exported
definitions directly. The harness requires an object-bound proven entry
and checks that an incorrect return in a separate copy fails the contract.
Both `negative_subset_boundaries` and `e2e_safety_subset`
check those diagnostics and the absence of an output object. The latter
also checks that the manifest names every Annex X construct exactly once.

The rest of the test fixtures are held to the same standard. Every fixture the
compiler accepts has a refused twin, the same program with one thing false,
listed in `tests/fixtures/negative/twins/manifest.tsv` and checked by
`negative_refused_twins`. It compiles 183 twins beside their fixtures,
including any imported units. Another 188 fixtures have counterparts
checked by their own scripts. Twelve fixtures are themselves the refused
half of a pair and 26 fixtures are exempt, each
with its reason, because they state no claim (ordinary C++ clients, among them
programs using C++L words as their own names, tampered erasures, a C++ type
error). A fixture added without a row fails the test.
