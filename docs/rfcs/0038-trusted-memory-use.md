# RFC 0038: Using a trusted memory Law at a program point

## Status

Draft for a future language version. C++L 1.2.0 has no such statement.
This proposal leaves its frozen [specification](../SPEC.md) and
[grammar](../GRAMMAR.md) intact. All examples marked proposed require
a language revision.

## Decision

Keep `readable(p, n)` and `writable(p, n)`. Add one proof-only statement
to a verified body, at the point where an external guarantee is needed.

```cpp
// Proposed
readable(p, n) by receive_buffer(p, n);
```

The left side states the permission the body will use. The right side
names the one explicit `trusted law` supplying it. The compiler checks
the application and its premises. An auditor must justify the Law.
No permission becomes available until this statement succeeds.

Use the existing contract form when the caller can establish the permission.

```cpp
verified void clear_first(unsigned* p)
    expects (writable(p))
{
    *p = 0u;
}
```

A verified caller of `clear_first` still owes `writable(p)`. In the proposed
form below, the caller owes the stated entry conditions. The implementation
takes responsibility for naming the external assumption.

```cpp
// Proposed. The environment and its predicate are described below.
trusted law receive_buffer(const unsigned* p, unsigned n)
    expects (is_receive_range(p, n))
    proves (readable(p, n));

verified unsigned first_word(const unsigned* p, unsigned n)
    expects (is_receive_range(p, n) && n > 0u)
    ensures (result <= 255u)
{
    readable(p, n) by receive_buffer(p, n);
    return p[0] & 255u;
}
```

This is a schematic interface. `is_receive_range` stands for an
application-specific, independently checked, total, pure predicate identifying
the intended buffer and count. It must be meaningful before the read.
An external prototype or a predicate which reads `p[0]` using the requested
permission cannot serve this purpose (PURE-003 through PURE-006). The
external guarantee includes live, initialized storage and valid provenance
at every permitted application. If a program cannot express that boundary
accurately, use a caller precondition or validate the input.

A Law quantifies over **all** its parameters (TRUSTED-005). In particular,
`expects (n <= 64u)` alone would admit a read from a null or dangling pointer
for `n == 1u`. The `device_window` in the trust-report fixture illustrates
reporting. Its name has no language meaning and its premise is too weak for
this example. Restricting the sites that use a Law does not narrow the
assumption it declares.

## What 1.2.0 already decides

| Question | Existing rule | Consequence for the design |
| --- | --- | --- |
| Who owes an entry condition? | CONTRACT-001, CONTRACT-003, CONTRACT-005, VERIFIED-013, CONTRACTCOMP-002 | Keep the public contract and all caller obligations unchanged. |
| Where can a Law be named? | LAW-003, LAW-008, TRUSTED-006 through TRUSTED-009, GRAMMAR §§5 and 24 | Contracts resolve ordinary C++ names. Introduce a narrowly delimited evidence reference in a body. |
| What can a memory Law admit? | VERIFIED-036 through VERIFIED-038, VERIFIED-044, VERIFIED-046, TRUSTED-003 | It admits the stated access. Non-nullness, a null guard or an unmet demand cannot supply it. |
| When can a fact be used? | JUDGMENT-002 through JUDGMENT-004, VERIFIED-024 through VERIFIED-028, VERIFIED-039 through VERIFIED-043, Annex E.24 | Check each incoming state and invalidate facts with the affected storage. |
| What must still be proved? | PROOF-016, PROOFSRC-005, TRUSTED-007, VERIFIED-047, ADMISSIBLE-016 and ADMISSIBLE-017 | Check arguments, membership, premises, definedness and bounds before relying on them. |
| What crosses a call or translation unit? | VERIFIED-014 through VERIFIED-018, TUBOUND-002, TUBOUND-006, TUBOUND-010, TUBOUND-014 | Export the dependency with the contract. The local permission does not escape. |
| Can a foreign call or an unsafe block supply evidence? | FFI-001 through FFI-003, ORTHOTRUST-001, INTERACT-020 through INTERACT-023 | Preserve the boundary and its effects. A runtime check has its own status. |

The gap is the **use site**. VERIFIED-044 permits a declaration.
[GRAMMAR §24](../GRAMMAR.md#24-trusted-declarations) currently permits only
a proof statement to use a trusted Law. The memory channel in [RFC 0014](0014-memory-validity-obligations.md)
has no logical proof goal for a permission. TRUSTED-008 rules out consulting
all declared Laws when a dereference fails. Even `contradiction` in a verified
body requires a proof of impossibility and ends the path (VERIFIED-045).
There is no way to name a memory Law and continue with the authorized access.

| What the author writes | Who supplies the permission? |
| --- | --- |
| `expects (readable(p, n))` | Each verified caller must establish it at the call. |
| `trusted law L(...) proves (readable(p, n));` | The author declares an external assumption. Its declaration alone grants no access in a body. |
| `readable(p, n) by L(p, n);` (proposed) | The body explicitly relies on that assumption after discharging its premises. |

## Proposed grammar and lookup

```ebnf
memory-use ::= ("readable" | "writable") "(" identifier ["," count] ")"
               "by" identifier "(" [argument-list] ")" ";"
count ::= specification-expression
argument-list ::= argument-expression {"," argument-expression}
```

Recognize a complete statement only as a direct item of a compound statement
in a verified body, outside an unsafe region. The subject is a named pointer
parameter, passed by value, with a modeled pointee. Counts are integral.
The first revision supports a single unguarded pointer capability as the
Law's conclusion. Refuse mixed or multiple conclusions, views, casts of
the pointer, computed addresses, ownership, borrowing, class-scope Laws
and dependencies on unmodeled storage. A failed application diagnoses
the statement even if the body never uses the permission.

Read the effective preprocessed tokens. Only a bare access name with balanced
operands followed by a separate `by` in this position opens the new form.
Ordinary calls such as `readable(p, n);`, qualified names, member calls,
macros and C++ declarations keep their meaning. Give any valid ordinary C++
interpretation precedence. Refuse uncertain recognition before erasure.
An imported module must never cause an ordinary call to disappear. Do not
recognize the statement in an expression, an unbraced substatement, a
contract, a nested unverified function or a proof declaration.

Only the identifier after `by` uses formal evidence lookup. Apply the
earlier-declaration and namespace rules of LAW-008 and the name uniqueness
rule of TRUSTED-009 before selecting the kind of evidence. A proof, a logical
Law or another memory Law sharing the evidence name cannot be silently
discarded to obtain a match. No ADL, implicit instantiation, qualified Law
name or fallback to a C++ function. Clang resolves the ordinary operands
at the statement after template substitution. Each specialization is checked
separately. Unsupported lookup fails closed.

## Checking one use

For a statement `readable(p, k) by L(a, n);`, let the resolved Law have
premise `P` and conclusion `readable(q, m)`. On each incoming route perform
the following checks in order.

1. Resolve the arguments in the current storage state. Require the exact
   arity, supported binding and type conversions, definedness and every
   parameter membership obligation. Reject side effects, hidden calls with
   effects, invalid lifetimes and unsupported conversions.
2. Instantiate the Law capture-safely at those values. Establish the
   instantiated premise with the ordinary evidence checker using only
   facts available **before** the statement. A missing premise means
   `true`. No circular use of the requested access is possible.
3. Match the access kind, the resolved pointer parameter and its current
   version, and the pointee type including cv and refinements. Require the
   same parameter as the instantiated subject. Neither equal spelling nor
   equality of pointer values transfers a capability. A write through a
   const path is ill-formed. A write permission never certifies initial
   contents. A read permission never grants a write.
4. An omitted pointer count denotes one element. At declaration check
   the Law's extent under its premises even when unused. At the use check
   both instantiated counts for definedness and membership and prove
   `0 <= k <= m` over exact integers, without mixed-sign C++ promotions.
   Only the requested prefix is available. Zero grants no access and
   implies nothing about nullness. Every later subscript still owes its
   own bound, including `0 < k` for `*p`.
5. Record a use with the declaration identity, instantiation, checked
   obligations, source range, region, version, kind and extent. Add the
   permission to the current storage state only after all checks succeed.
   The permission has origin `TrustedLaw`. A named use always contributes
   a dependency, including when another permission would have sufficed.

The conclusion is a fact of the storage analysis. The kernel checks the
ordinary value propositions in steps 1, 2 and 4. No Boolean proxy, axiom,
logical proof constructor, conversion, rewrite or termination rule is
introduced. A use never proves a refinement predicate, establishes purity,
changes an effect summary by fiat or discharges a descent obligation.

## Scope, calls and invalidation

The grant starts after the statement and ends at the earlier of invalidation
or exit from its enclosing block. It is local to routes that executed the
statement. It cannot justify an earlier read, a sibling branch, an iteration
entered without it, a catch handler outside its scope or a postcondition.
Recheck on each loop traversal. Refuse jumps that bypass a required grant.

Freeze the requested extent at its current logical value. A later assignment
to the count cannot enlarge the grant. Use the existing place, version,
alias and effect analysis. A write invalidates facts about previous contents
even when the access right survives. Expiry, destruction, deallocation,
reallocation and possible invalidation through calls revoke affected grants.
No stale grant survives an unknown effect, an unsafe boundary or unmodeled
interference. A later application needs fresh evidence. Reject a conflict
with known lifetime or access restrictions. No volatile, atomic, concurrent
or device I/O semantics are supplied by this statement.

A checked call can use the grant to meet its existing precondition subject
to the usual place, direction and count checks. Apply the callee's effects
and exceptional summaries. The caller of the containing function inherits
its trust dependencies, never a new right to dereference its own argument.
Keep constructor, destructor, override, dispatch and recursion checks intact.
Refuse contexts whose relevant lifetime or control flow is unmodeled.

## Trust, profiles and artifacts

The new trusted code is in the correspondence layer that resolves the use,
checks the binding and scopes the grant, and in the reporting and interface
code that retains its provenance (TCB-CAP-001 through TCB-CAP-003,
TCB-CAP-007 through TCB-CAP-010, TCB-TRUST-007). A bug there could justify
an invalid access while every arithmetic proof still checks. The logical
kernel, solver policy and backend receive no new authority.

Keep the declaration `TRUSTED`. Record each use and each affected claim
in text, JSON and editor results. Propagate direct and transitive dependencies
to a fixed point across calls and recursive groups. Keep distinct the Law,
its individual applications, checked value obligations, unsafe execution,
runtime validation and external records. Never report a dependent claim as
assumption-free. A missing or ambiguous link fails verification.

Version the affected interfaces and evidence inventory. Include the Law's
complete semantic identity and its uses in result identities, cache keys
and re-exports. Reject missing, reordered, stale, substituted or unrecognized
records. A logical recheck alone cannot certify storage validity. Refuse
publication or replay modes unable to retain or independently check their
claimed evidence. Erased ABI identity cannot stand in for proof metadata.

Under `memory-safe-strict`, refuse even an unused declaration (MEM-039).
Under `memory-safe`, refuse the new statement until the resource certificate
and independent checker can express the exact authorized transition
(MEM-021, MEM-028, MEM-032, MEM-047). A future extension must prevent
duplication of authority and limit any result depending on the grant to
Conditional at best (MEM-041, MEM-053, MEM-054). Do not weaken the profile
to admit the ordinary-mode syntax.

## Runtime, compatibility and diagnostics

Erase the words and keep the terminating semicolon, source coordinates
and permitted directives as for ERASE-016 through ERASE-018. Apply ERASE-019
to instantiation effects. Emit no call, read, check, temporary, symbol,
ABI argument or type change. Keep the actual C++ access and all runtime
validation. Compare against hand-erased C++ in every supported mode,
including overloads, templates, constant evaluation, normal and exceptional
exits and C linkage.

Point a refusal at the use and cite the declaration. Show the requested
and supplied permissions, current arguments, failed premise or count,
relevant path facts and any invalidating operation. For example, a request
for `writable(p, 4)` from `readable(p, 8)` fails on permission kind even
though the length fits.

## Alternatives considered

| Form | Reason for the decision |
| --- | --- |
| `expects (readable(p, n))` | Preferred whenever the caller supplies the capability. No assumption is introduced. |
| `expects (readable(p, n) by L(p, n))` | Changes who owes one part of a public precondition and introduces formal lookup inside a contract (LAW-008). Cannot use facts learned later. |
| A function-level `by` clause | Adds ordering, redeclaration and override rules and grants access earlier than necessary. |
| `using L(p, n);` | Repurposes a C++ keyword (WORD-006) and hides the permission at the use site. |
| `apply L(p, n);` | Existing `apply` works backwards from a proof goal. A verified path has no such goal (WORD-002, PROOF-007). |
| `trusted { ... }` or automatic search | Adds a second source of trust or lets a failed access silently select an assumption (TRUSTED-004, TRUSTED-008). |

The chosen form repeats operands. This makes the exact permission and any
narrowing visible at the access site. It also requires a new statement in
the control-flow analysis and a separate dependency record for memory uses.

## Acceptance criteria

- Exercise read and write, single element and prefix, signed and unsigned
  extents, zero, guarded path, checked call, shadowed local and template
  specialization. Compare runtime output, source locations and ABI with
  hand-erased twins.
- Reject a missing or ambiguous name, a logical Law, a proof, incorrect
  arity, an unmet or circular premise, wrong pointer or version, changed
  pointee, write through const, missing membership, negative or overflowing
  count, range one too long, and a read through a zero grant.
- Exercise invalidation through aliases, unknown calls, deallocation,
  unwinding, loops, bypassed paths and unsafe code. Mutate each grant,
  invalidation and closure check independently and require detection.
- Check used and unused reporting, transitive calls and recursive groups,
  three-unit re-export, cache invalidation, tampered evidence, profile refusal
  and refusal to publish a failed build.
- Preserve the existing negative cases for proof declarations claiming
  capabilities and for naming a memory Law as logical evidence.

Before implementation, revise SPEC and GRAMMAR together in a new version.
Specify the additional context of `by` (WORD-010), the new evidence lookup
site (LAW-008, TRUSTED-006 through TRUSTED-009), the storage transition,
profile refusal, reporting and erasure. Update the agent manifests and
verification matrix, and version affected records. The open design question
for a later RFC is how to represent an external grant in a replayable
resource certificate without duplicating authority.
