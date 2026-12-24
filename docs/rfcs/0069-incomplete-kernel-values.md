# RFC 0069 — Incomplete kernel values: valueless variants and empty Boxes

## Status and scope

Accepted. Implemented in C++L 1.2.0.

The change is in `kernel/src/check.cpp` and `kernel/src/context.cpp`. No header,
no public signature, no enumerator, no syntax and no SPEC rule changes. No
axiom, trusted Law or trusted step is added.

## Motivation

The recursive kernel data are `std::variant`s (`Type::node`, `Term::node`,
`Proposition::node`, `ProofTerm::node`, `ArithmeticCertificate::node`) and
`Box<T>` indirections. Both have a state that denotes nothing:

- A variant is *valueless* after an exception thrown while a new
  alternative was being constructed in it ([variant.status]). A caller
  reaches it with `node.emplace<A>(x)` whenever the construction of `A` from
  `x` throws, for example on `std::bad_alloc`. Every alternative of the five
  variants except the trivially copyable ones can be left in this state by
  libstdc++, libc++ and the MSVC library.
- A `Box` that was moved from is live and empty (`box.hpp`).

Such an object can be passed to every public entry point, since they take
their arguments by reference or by value and a valueless variant copies and
moves without an exception.

### The defect

`check` converted `SubstitutionOverflow` and `InvalidBoxAccess` into a
Rejection. It did not convert `std::bad_variant_access`, and the code below
it reads variants with `std::get` and `std::visit`:

1. `validate_proposition` tries `std::get_if` for six alternatives and then
   reads `std::get<Eq>(proposition.node)`. Reproducer: a goal whose `node` is
   valueless, any evidence.

   ```cpp
   k::Proposition goal = k::Proposition::equality(u32, zero, zero);
   try { goal.node.emplace<k::Eq>(Throws<k::Eq>{}); } catch (const Interrupted&) {}
   k::check({}, goal, k::ProofTerm::reflexivity(), {});   // std::bad_variant_access escaped
   ```

   (`Throws<A>` has a conversion to `A` that throws; see the test.)
2. `is_supported(const Type&)` ends in `std::get<ValueType>(current.node)`.
   Reproducer: a quantifier whose binder is valueless.
3. `type_of` and `normalize` dispatch with `std::visit`. Reproducer: an
   equality one side of which is valueless.
4. `Checker::check` (`certificate.cpp`) ends in
   `std::get<DisjunctionCases>(certificate.node)`, and `refutes` converts only
   `InvalidBoxAccess`. Reproducer: the goal `0 == 0`, evidence
   `ProofTerm::linear_arithmetic({}, certificate)` with a valueless
   `certificate.node`.

`Context::define` converted nothing. Reproducer:
`context.define(Definition{DefId{0}, "f", {}, u32, body})` with a valueless
`body.node` left `define` by `std::bad_variant_access` from the `std::visit`
of `type_of_impl`; a valueless parameter or result type did the same from
`is_supported`.

The public `type_of` and `normalize` had the same defect, for the same
reason.

An empty Box did not escape `check`: `Box::get` throws `InvalidBoxAccess`,
which `check` turned into `Rejection{MalformedProofTerm, "empty recursive
kernel value"}` and `refutes` into a refusal that `check_under` reported as
`ProofShapeMismatch`. `Definition`, `Type` and `Term` hold no Box. So for a
Box the defect was not an escape but that the refusal was an exception caught
in the middle of the check, which no theorem of the native refinement covered.

Neither state could be accepted: an Acceptance requires every Box of the goal
and of the evidence to be read and every variant in them to be inspected
(each rule reads all of its parts on its accepting path; a type is walked by
`is_supported`, a term by `type_of`). The defect was that the kernel answered
with an exception where its contract is an answer by value
(`std::expected`), and that callers which treat a kernel exception as fatal
could be terminated by an input.

## Design

### A. Guards in `check` and `Context::define`

Both entry points visit their arguments once, before anything else reads them.
A visit answers whether the object is *whole*: every variant below it holds one
of its alternatives and every Box an object. The visit does not recurse. What is
still to be visited waits in vectors of pointers, one vector for each kind of
object (`std::vector<const Type*>` and so on), and a loop takes one variant from
the vectors in each turn until none waits. An object nested to any depth is
therefore visited within the stack of the one call. The visit

- reads a variant only through `std::holds_alternative` and `std::get_if`,
  which are total, and a Box only through `Box::get_if`, which is `noexcept`,
  and leaves waiting only what it found present;
- names every alternative and ends in `return false`, so a valueless
  variant, and an alternative added later without a line here, are refused
  (fail closed);
- asks for storage only for its vectors. A refused request leaves the call as
  `std::bad_alloc`, as every other failure of the kernel to get storage does;
  the vectors are released and nothing else has changed.

`check` has five vectors and five visits (type, term, certificate, proposition,
proof term) and refuses

- a goal that is not whole with
  `Rejection{MalformedProposition, "proposition holds a valueless variant or an empty Box"}`,
- otherwise evidence that is not whole with
  `Rejection{MalformedProofTerm, "proof term holds a valueless variant or an empty Box"}`.

The guard stands after the test of `max_term_depth`, which reads only the
limits, and before the first `FrameBuffer` is created. The vectors end before
that.

`Context::define` has two vectors and two visits (type, term) after the test for
a duplicate identifier, which reads only `definition.id`, and refuses

- a parameter or result type that is not whole with
  `CoreError{MalformedType, "definition holds a valueless type"}`,
- otherwise a body that is not whole with
  `CoreError{MalformedPrimitive, "definition body holds a valueless term or type"}`.

No enumerator is added, so no header changes. `MalformedPrimitive` is the
nearest existing kind for a term that is no term.

The order of the visit is free, since the answer is a conjunction: the loop
takes the variant put last, types before terms before certificates before
propositions before proof terms. The goal is visited to the end before the
evidence is touched, so a goal that is not whole is refused as such whatever the
evidence holds.

### B. `type_of` and `normalize`

Both are function-try-blocks that turn `std::bad_variant_access` into
`CoreError{MalformedPrimitive, …}`, the pattern `arithmetic_system`
(`linear.cpp`) already used. They change no state, so the conversion at their
boundary is exact. A guard is not used here because both functions are
called from inside `check` for every term (`validate_proposition`,
`check_under`, linear arithmetic), where a visit of the term and of every
local type on each call would be paid again and again for arguments the
guard of `check` has already visited.

## Behaviour

`whole` below means: no valueless variant and no empty Box anywhere in the
object.

### `check`

| Input | Before | After |
| --- | --- | --- |
| `max_term_depth` is the maximum | `CoreFailure` | the same; the arguments are not read |
| goal and evidence whole | any result | **the same result**: the same Acceptance, or the same Rejection kind and detail, after the requests of the vectors and then the same allocation requests in the same order; or `std::bad_alloc` when a request of the vectors is refused |
| goal not whole | one of: `std::bad_variant_access` escapes; `MalformedProofTerm` "empty recursive kernel value"; another Rejection met earlier on the way (depth, an unsupported binder, an ill-typed side) | `MalformedProposition`, "proposition holds a valueless variant or an empty Box"; or `std::bad_alloc` when a request of the vectors, or the request for the text of the refusal, is refused |
| goal whole, evidence not whole | one of: `std::bad_variant_access` escapes; `MalformedProofTerm` "empty recursive kernel value"; `ProofShapeMismatch` (a valueless proof term, an empty Box in a certificate); another Rejection met earlier | `MalformedProofTerm`, "proof term holds a valueless variant or an empty Box"; or `std::bad_alloc` as above |

No input that was accepted is refused, and no input that was refused or that
threw is accepted: the guard only adds refusals, and it adds them only for
objects that are not whole, none of which was accepted. For whole arguments
the guard answers yes and the function continues with the text it had.

No input overflows the stack in the guard: its use of the stack does not grow
with the object. An object that the kernel refused by value before is refused by
the same value, whatever its nesting.

A gap is now found wherever it is. Before, evidence with a gap in a part
that no rule reached (below a rule that had already been refused for another
reason) was refused for that other reason; now the gap is the refusal.

The two existing handlers stay. After the guard no path of `check` reaches
`catch (const InvalidBoxAccess&)`; it still answers for a visit that has fallen
behind the data.

### `Context::define`

| Input | Before | After |
| --- | --- | --- |
| the identifier is taken | `DuplicateDefinition` | the same; nothing else is read |
| types and body whole | any result | **the same result**; or `std::bad_alloc` when a request of the vectors is refused |
| a parameter or result type not whole | `std::bad_variant_access` escapes from `is_supported`, or `MalformedType` "unsupported or malformed core type" for an earlier parameter | `MalformedType`, "definition holds a valueless type"; or `std::bad_alloc` when a request of the vectors or for the text is refused |
| types whole, body not whole | `std::bad_variant_access` escapes from `type_of_impl`, or another refusal met earlier in the body or for an unsupported type | `MalformedPrimitive`, "definition body holds a valueless term or type"; or `std::bad_alloc` as above |

The Context is unchanged by every refusal and by every failure to get storage,
as before. A definition that was admitted is admitted; none that was refused is
admitted.

### `type_of`, `normalize` (part B)

A call that returned returns the same. A call that threw
`std::bad_variant_access` returns `CoreError{MalformedPrimitive, …}`. In
particular `type_of` still succeeds for a term that names no binder when a
binder's type is valueless, since that type is not read; the test pins this.

### Not changed

The `describe` overloads (`types.cpp`, `proposition.cpp`, `context.cpp`) and
`operator==` have no error channel. `describe` on an object that is not
whole still throws; equality does not throw. Their precondition, a whole
object, is what `check`, `define`, `type_of` and `normalize` now establish
before calling them.

## Cost

- `check`: one read-only visit of the goal and of the evidence before
  validation, with one push and one pop of a pointer for each variant. The
  vectors ask for storage as they grow (8 * 2^k bytes; measured: 8.5 requests a
  call on fuzzed input, at most 496 bytes) and release it before validation
  starts. A variant that waits costs 8 bytes and is at least 56 bytes of the
  caller's object.
- Stack: none that grows with the object. A whole goal nested deeper than
  `max_term_depth` was refused at depth `max_term_depth + 1` before; now the
  visit goes through the whole object first, in the vectors, and then validation
  refuses it as before. The first candidate of this RFC recursed to the nesting
  of the object. It was killed by the stack on objects the kernel refuses by
  value (nesting about 130600 on a stack of 8 MB, 8000 on 512 KB), so it is not
  the solution.
- Measured on 247 recorded evidence files (257 calls of `check`, 246925
  variants), time inside `check`: +3.5 %, which is 1.6 ms of all these calls (the
  recursive candidate beside it: +1.5 %).
- `Context::define`: one visit of the parameter types, the result type and the
  body.
- `type_of`, `normalize`: nothing on the path that returns.

## Soundness

```text
Soundness impact: None for acceptance. The set of accepted (context, goal,
  evidence) triples and of admitted definitions is unchanged; inputs that are
  not whole move from "exception or refusal" to "refusal".
TCB impact: check.cpp grows by 264 lines and context.cpp by 106, inside the
  trusted kernel. The guards read only, end on every object, and fail only for
  want of storage. check.cpp includes <vector>.
New assumptions: None.
Runtime-model impact: `check` and `Context::define` ask for storage before
  validation; a refused request leaves as `std::bad_alloc`.
Required negative tests: tests/kernel/incomplete_values_test.cpp (valueless
  variant and empty Box at every kind of position, in goal, evidence,
  certificate, definition; whole inputs unchanged; depth limit first;
  duplicate identifier first; Context unchanged);
  tests/kernel/nested_values_test.cpp (objects nested 300000 deep are answered
  as the kernel without the guard answers them, `check` on a stack of 512 KB);
  tests/kernel/guard_allocation_test.cpp (every request refused in turn:
  `std::bad_alloc` or the ending of the kernel without the guard, nothing left
  allocated, the Context and the arguments as before).
Blocking issues: None.
```

## Pinned sources and proofs

Both files are pinned: `tools/formal/native-source.blobs` has their new blobs,
`tools/formal/capture_native_sources.sh` the ranges of their fragments, and
`formal/rocq/NativeKernelText.v` their text.

- The visit is specified in `NativeKernelGuardWalks.v`, with one lemma for each
  lambda and one for the loop, whose measure is the number of variants that
  wait.
- `NativeKernelGuardPasses.v`: on whole objects the visit ends in a failure to
  get storage or lets the call go on as the body without it does. So the proofs
  about the rest of the two bodies stay what they were.
- `NativeObligations.v` has the statements about objects with a gap: a call of
  either entry ends (`native_kernel_terminates_on_gaps`), with the refusal above
  or with a failure to get storage (`native_kernel_refuses_gaps`), and every
  whole object keeps the guarantee (`native_kernel_keeps_whole`), with their
  counterparts for `define`. The proofs are in `NativeKernelOpenRefusal.v`,
  `NativeKernelOpenWhole.v`, `NativeKernelOpenDefinitionRefusal.v` and
  `NativeKernelOpenDefinitionWhole.v`.
- The universal refinement speaks of these calls too: `NativeUnrScope.m7` has
  the conjunct `every_gap`, and its host has starts for a `check` and a `define`
  whose objects have a gap ([UNR.md](../../tools/formal/UNR.md)).

For `define`, "memory is as it was" is false of a refusal, because a Definition
passed by `std::move` is left moved from. `refuses_definition` follows the
registered `handed_over` and says separately that the Context reads as before.

## Alternatives

- **Convert the exception only** (`catch (const std::bad_variant_access&)` on
  `check` and `define`, as in part B). Two lines for each entry point and no
  visit. Rejected for the two entry points the refinement is stated
  about: the refusal would then be reached by unwinding out of the middle of
  validation with live `FrameBuffer`s, and proving it requires the whole
  typing and checking refinement again for objects that are not whole. With
  the guard a gap is refused before anything else runs, and every existing
  theorem about whole arguments applies to the continuation unchanged.
- **A recursive walk.** It needs no storage and is a little faster, but its use
  of the stack grows with an object that the caller chooses. Rejected
  for that (see [Cost](#cost)).
- **A walk bounded by `max_term_depth`.** It keeps the stack bound for
  hostile depth, but a whole object deeper than the bound would then be
  refused by the guard with a detail and, for evidence, possibly a kind
  other than the one validation gives it, so "whole arguments get the
  same result" would no longer hold.
- **One copy of the visits of a type and a term.** `check` and `define` each
  carry them, because the change is confined to two files and no header. Sharing
  them needs a declaration both files see: two functions in `context.hpp` (a
  public addition and a third pinned file), or an internal header (one more
  pinned source).
- **A guard in `type_of` and `normalize`** in place of the handler. Uniform,
  and provable like A, but it visits the term and all local types on every
  call from inside `check`, and `type_of` would refuse a valueless binder
  type that the term does not name, which succeeds today.
- **Fail closed where the value is read** (`std::get_if` in place of the
  final `std::get` in `validate_proposition`, `check_under`, `is_supported`,
  `Checker::check`; a test before every `std::visit`). It touches at least
  five pinned files and every captured fragment in them.
