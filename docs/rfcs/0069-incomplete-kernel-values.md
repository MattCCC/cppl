# RFC 0069 — Incomplete kernel values: valueless variants and empty Boxes

## Status and scope

Proposed. **Not applied.** Nothing under `kernel/` is changed by this RFC as
it stands: the change below is a candidate that waits for the owner's
approval, because it changes what the kernel refuses and adds a traversal to
two entry points. `tests/kernel/incomplete_values_test.cpp` is written against
the candidate and is registered only together with it.

The candidate touches `kernel/src/check.cpp` and `kernel/src/context.cpp`.
No header, no public signature, no enumerator, no syntax and no SPEC rule
changes. No axiom, trusted Law or trusted step is added.

What is stated here about the candidate was established by reading the
source and by a syntax-only compilation of the two candidate files and the
test (`-std=c++23 -fsyntax-only` with Clang and GCC). Nothing was built or
run. Part A is proved in Rocq of the candidate text
([Pinned sources and proofs](#pinned-sources-and-proofs)).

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

`check` converts `SubstitutionOverflow` and `InvalidBoxAccess` into a
Rejection. It does not convert `std::bad_variant_access`, and the code below
it reads variants with `std::get` and `std::visit`:

1. `validate_proposition` (check.cpp:54–107) tries `std::get_if` for six
   alternatives and then reads `std::get<Eq>(proposition.node)`.
   Reproducer: a goal whose `node` is valueless, any evidence.

   ```cpp
   k::Proposition goal = k::Proposition::equality(u32, zero, zero);
   try { goal.node.emplace<k::Eq>(Throws<k::Eq>{}); } catch (const Interrupted&) {}
   k::check({}, goal, k::ProofTerm::reflexivity(), {});   // std::bad_variant_access escapes
   ```

   (`Throws<A>` has a conversion to `A` that throws; see the test.)
2. `is_supported(const Type&)` (types.cpp:78–103) ends in
   `std::get<ValueType>(current.node)`. Reproducer: a quantifier whose binder
   is valueless.
3. `type_of` and `normalize` dispatch with `std::visit`. Reproducer: an
   equality one side of which is valueless.
4. `Checker::check` (certificate.cpp:43–74) ends in
   `std::get<DisjunctionCases>(certificate.node)`, and `refutes` converts only
   `InvalidBoxAccess`. Reproducer: the goal `0 == 0`, evidence
   `ProofTerm::linear_arithmetic({}, certificate)` with a valueless
   `certificate.node`.

`Context::define` converts nothing. Reproducer:
`context.define(Definition{DefId{0}, "f", {}, u32, body})` with a valueless
`body.node` leaves `define` by `std::bad_variant_access` from the `std::visit`
of `type_of_impl` (context.cpp:42); a valueless parameter or result type does
the same from `is_supported`.

The public `type_of` and `normalize` have the same defect, for the same
reason.

An empty Box does not escape `check`: `Box::get` throws `InvalidBoxAccess`,
which `check` turns into `Rejection{MalformedProofTerm, "empty recursive
kernel value"}` and `refutes` into a refusal that `check_under` reports as
`ProofShapeMismatch`. `Definition`, `Type` and `Term` hold no Box. So for a
Box the defect is not an escape but that the refusal is an exception caught
in the middle of the check, which no theorem of the native refinement covers
(`tools/formal/audit/residual_trust.tsv`, row `empty-box`).

Neither state can be accepted: an Acceptance requires every Box of the goal
and of the evidence to be read and every variant in them to be inspected
(each rule reads all of its parts on its accepting path; a type is walked by
`is_supported`, a term by `type_of`). The defect is that the kernel answers
with an exception where its contract is an answer by value
(`std::expected`), and that callers which treat a kernel exception as fatal
can be terminated by an input.

## Design

### A. Guards in `check` and `Context::define`

Both entry points walk their arguments once, before anything else reads
them, with recursive generic lambdas in the idiom of `is_supported`
(`[&](auto&& self, const T& current) -> bool`). A walk returns whether the
object is *whole*: every variant below it holds one of its alternatives and
every Box an object. A walk

- reads a variant only through `std::holds_alternative` and `std::get_if`,
  which are total, and a Box only through `Box::get_if`, which is `noexcept`,
  and descends only into what it found present;
- names every alternative and ends in `return false`, so a valueless
  variant, and an alternative added later without a line here, are refused
  (fail closed);
- allocates nothing and cannot throw.

`check` has five walks (type, term, proposition, certificate, proof term)
and refuses

- a goal that is not whole with
  `Rejection{MalformedProposition, "proposition holds a valueless variant or an empty Box"}`,
- otherwise evidence that is not whole with
  `Rejection{MalformedProofTerm, "proof term holds a valueless variant or an empty Box"}`.

The guard stands after the test of `max_term_depth`, which reads only the
limits, and before the first `FrameBuffer` is created.

`Context::define` has two walks (type, term) after the test for a duplicate
identifier, which reads only `definition.id`, and refuses

- a parameter or result type that is not whole with
  `CoreError{MalformedType, "definition holds a valueless type"}`,
- otherwise a body that is not whole with
  `CoreError{MalformedPrimitive, "definition body holds a valueless term or type"}`.

No enumerator is added, so no header changes. `MalformedPrimitive` is the
nearest existing kind for a term that is no term.

### B. `type_of` and `normalize`

Both become function-try-blocks that turn `std::bad_variant_access` into
`CoreError{MalformedPrimitive, …}`, the pattern `arithmetic_system`
(linear.cpp) already uses. They change no state, so the conversion at their
boundary is exact. A guard is not used here because both functions are
called from inside `check` for every term (`validate_proposition`,
`check_under`, linear arithmetic), where a walk of the term and of every
local type on each call would be paid again and again for arguments the
guard of `check` has already walked.

B is independent of A and can be approved or declined separately. It is the
second hunk of the `context.cpp` diff.

## Behaviour

`whole` below means: no valueless variant and no empty Box anywhere in the
object.

### `check`

| Input | Before | After |
| --- | --- | --- |
| `max_term_depth` is the maximum | `CoreFailure` | the same; the arguments are not read |
| goal and evidence whole | any result | **the same result**: the same Acceptance, or the same Rejection kind and detail, or the same storage failure, after the same allocation requests in the same order |
| goal not whole | one of: `std::bad_variant_access` escapes; `MalformedProofTerm` "empty recursive kernel value"; another Rejection met earlier on the way (depth, an unsupported binder, an ill-typed side) | always `MalformedProposition`, "proposition holds a valueless variant or an empty Box" |
| goal whole, evidence not whole | one of: `std::bad_variant_access` escapes; `MalformedProofTerm` "empty recursive kernel value"; `ProofShapeMismatch` (a valueless proof term, an empty Box in a certificate); another Rejection met earlier | always `MalformedProofTerm`, "proof term holds a valueless variant or an empty Box" |

No input that was accepted is refused, and no input that was refused or that
threw is accepted: the guard only adds refusals, and it adds them only for
objects that are not whole, none of which was accepted. For whole arguments
the guard returns true and the function continues with the text it had.

A gap is now found wherever it is. Before, evidence with a gap in a part
that no rule reached (below a rule that had already been refused for another
reason) was refused for that other reason; now the gap is the refusal.

The two existing handlers stay. After the guard no path of `check` reaches
`catch (const InvalidBoxAccess&)`; whether to remove it is a separate
decision (it still answers for a walk that has fallen behind the data).

### `Context::define`

| Input | Before | After |
| --- | --- | --- |
| the identifier is taken | `DuplicateDefinition` | the same; nothing else is read |
| types and body whole | any result | **the same result** |
| a parameter or result type not whole | `std::bad_variant_access` escapes from `is_supported`, or `MalformedType` "unsupported or malformed core type" for an earlier parameter | always `MalformedType`, "definition holds a valueless type" |
| types whole, body not whole | `std::bad_variant_access` escapes from `type_of_impl`, or another refusal met earlier in the body or for an unsupported type | always `MalformedPrimitive`, "definition body holds a valueless term or type" |

The Context is unchanged by every refusal, as before. A definition that was
admitted is admitted; none that was refused is admitted.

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

- `check`: one read-only traversal of the goal and of the evidence, one
  visit per variant and per Box, before validation. No allocation. The
  number of visits is the number of nodes of the two objects; validation and
  checking already visit each node of an accepted input at least once.
- Recursion depth: the walk recurses to the nesting depth of the object
  given, which the caller built. **This is a change for hostile input.**
  Before, a whole goal nested deeper than `max_term_depth` was refused at
  depth `max_term_depth + 1`; now the walk descends the whole object first
  and then validation refuses it as before. The stack a walk needs per
  level is two small frames (the walk and its Box helper); the destructor
  and the copy constructor of the same object recurse to the same depth with
  larger frames, so an object the caller can destroy can be walked. This is
  an argument, not a measurement.
- `Context::define`: one traversal of the parameter types, the result type
  and the body.
- `type_of`, `normalize`: nothing on the path that returns.

## Soundness

```text
Soundness impact: None for acceptance. The set of accepted (context, goal,
  evidence) triples and of admitted definitions is unchanged; inputs that are
  not whole move from "exception or refusal" to "refusal".
TCB impact: check.cpp +224 lines, context.cpp +102 lines of guard text inside
  the trusted kernel. The guards are read-only and total. No new dependency.
New assumptions: None.
Runtime-model impact: None.
Required negative tests: tests/kernel/incomplete_values_test.cpp (valueless
  variant and empty Box at every kind of position, in goal, evidence,
  certificate, definition; whole inputs unchanged; depth limit first;
  duplicate identifier first; Context unchanged).
Blocking issues: owner approval of the behavioural change (below). The Rocq
  correspondence of part A is proved; part B has none.
```

## Pinned sources and proofs

Applying the candidate changes the identity of two pinned files and nothing
else under `kernel/`:

- `tools/formal/native-source.blobs`: the blob of `kernel/src/check.cpp`
  (`851b9753…`) and of `kernel/src/context.cpp` (`52730d3b…`).
- `tools/formal/capture_native_sources.sh`, line ranges (0-based start, end
  exclusive). Only ranges at or after the entry points move; every fragment
  before them keeps its lines and its text.

  | Fragment | Now | With A and B | With A only |
  | --- | --- | --- | --- |
  | `public_check_source` (check.cpp) | 667 692 | 667 916 | 667 916 |
  | `acceptance_tail` (check.cpp) | 686 692 | 910 916 | 910 916 |
  | `captured_admission` (context.cpp) | 410 460 | 410 560 | 410 556 |
  | `captured_normalization_entry` (context.cpp) | 460 468 | 560 570 | 556 564 |

  The text of `acceptance_tail` is unchanged. The other three contain new
  text.
- `formal/rocq/NativeKernelText.v`: `source_19` and `source_20`
  (regenerated), hence `kernel_program`. Function numbers are found by name,
  and no function is added, since the walks are lambdas inside two existing
  functions.

Proofs that read the changed text:

- Exact-source layer: `NativePublicSource.v` (the text of `check`),
  `NativeTypingSource.v` and `NativeBuilderAdmission.v` (the text of
  `type_of`, of the admission and of the entry of `normalize`).
  `NativeAcceptance.v` reads the unchanged tail.
- Native refinement, body of `check` (`entry_point`):
  `NativeKernelAcceptance.v` and the modules that run the entry from its
  first statement (`NativeKernelPublicExecution`, `NativeKernelPublicTrace`,
  `NativeKernelEntryOrder`, `NativeKernelOrderedEntry`,
  `NativeKernelCombinedEntry`, `NativeKernelConfiguredEntry`,
  `NativeKernelNestedEntry`, `NativeKernelRecursiveEntry`, the
  `…Publication` and `…Public` families, `NativeKernelAllocationReplay`,
  `NativeKernelSoundness`): 30 modules name `entry_point`.
- Body of `Context::define` (`define_point`): `NativeKernelDefine.v`,
  `NativeKernelDefinitions.v`, `NativeKernelDefinitionRefinement.v`.
- Part B: the proofs of `type_of_refines` and `normalize_refines`
  (`NativeKernelInterface.v` states them) for the two public bodies.

For each of these the new obligation is the same: on whole arguments the
guard returns true without changing a cell that the continuation reads, and
the continuation is the text already proven. Of the candidate text this is
proved: the guard refuses no whole argument and only moves the counter that
numbers requests and objects (`NativeKernelGuardPasses.guard_moves_the_counter`,
`NativeKernelGuardDefineEntry.define_guard_moves_the_counter`). Every other
function runs alike in both programs
(`NativeKernelGuardDefineRun.candidate_known_runs`).

The statements of `tools/formal/audit/NativeObligations.v` do not change:
they name the entry points by file and function. New statements cover the
objects that are not whole. They are about the candidate text and leave
every module about the pinned text untouched (all in `formal/rocq/`):

- Text: `NativeKernelGuardText.v` has the guarded `check.cpp`,
  `NativeKernelGuardDefineText.v` the program with both files of part A.
- Statements: `NativeKernelOpenCoverage.v` for `check` and
  `NativeKernelOpenDefinition.v` for `Context::define`: a call with a gap is
  refused, it ends, such calls exist, and whole arguments keep the guarantee
  of the pinned text.
- Proofs: `NativeKernelOpenRefusal.v` and `NativeKernelOpenWhole.v` for
  `check`, `NativeKernelOpenDefinitionRefusal.v` and
  `NativeKernelOpenDefinitionWhole.v` for `Context::define`. The refusals are
  those of "Behaviour".
- `NativeKernelOpenSound.v`: the registered statements about `check` hold of
  the candidate, and what it publishes under a Context its own `define` built
  is sound, with no premise that an object is whole.

`AuditOpenObjects.v`, `AuditOpenWhole.v`, `AuditOpenDefinition.v` and
`AuditOpenSound.v` list the assumptions of each theorem: 106 answers, each
"Closed under the global context". Once the candidate is pinned, the modules
above that run the entry from its first statement have to be extended by the
guard.

One statement differs from the first draft. For `define`, "memory is as it
was" is false of a refusal, because a Definition passed by `std::move` is left
moved from. `refuses_definition` follows the registered `handed_over` and says
separately that the Context reads as before.

## Candidate change

Against `kernel/src/check.cpp` (blob `851b9753`) and `kernel/src/context.cpp`
(blob `52730d3b`). The first hunk of each file is part A, the second hunk of
`context.cpp` is part B.

```diff
--- a/kernel/src/check.cpp
+++ b/kernel/src/check.cpp
@@ -670,6 +670,230 @@
     if (limits.max_term_depth == std::numeric_limits<std::uint32_t>::max()) {
         return reject(RejectionKind::CoreFailure, "depth limit leaves no room for a checked successor");
     }
+
+    // A caller's object can be incomplete: an exception thrown while a variant
+    // is assigned leaves the variant valueless, and a Box that was moved from
+    // is empty. Such an object is no proposition and no proof, and reading it
+    // throws. Both arguments are therefore walked once before anything is
+    // checked. A walk returns whether every variant below holds one of its
+    // alternatives and every Box an object. It reads nothing it has not found
+    // present, allocates nothing and cannot throw.
+    const auto whole_type = [](auto&& self, const Type& current) -> bool {
+        if (std::holds_alternative<IntType>(current.node) || std::holds_alternative<FloatType>(current.node)) {
+            return true;
+        }
+        if (const auto* indexed = std::get_if<IndexedType>(&current.node)) {
+            for (const Type& element : indexed->element) {
+                if (!self(self, element)) {
+                    return false;
+                }
+            }
+            return true;
+        }
+        if (const auto* value = std::get_if<ValueType>(&current.node)) {
+            for (const Type& projection : value->projections) {
+                if (!self(self, projection)) {
+                    return false;
+                }
+            }
+            return true;
+        }
+        return false;
+    };
+    const auto whole_term = [&](auto&& self, const Term& current) -> bool {
+        if (std::holds_alternative<Var>(current.node) || std::holds_alternative<Literal>(current.node) ||
+            std::holds_alternative<FloatLiteral>(current.node)) {
+            return true;
+        }
+        if (const auto* call = std::get_if<Call>(&current.node)) {
+            for (const Term& argument : call->arguments) {
+                if (!self(self, argument)) {
+                    return false;
+                }
+            }
+            return true;
+        }
+        if (const auto* primitive = std::get_if<Prim>(&current.node)) {
+            for (const Term& argument : primitive->arguments) {
+                if (!self(self, argument)) {
+                    return false;
+                }
+            }
+            return true;
+        }
+        if (const auto* projection = std::get_if<Projection>(&current.node)) {
+            if (!whole_type(whole_type, projection->domain)) {
+                return false;
+            }
+            for (const Term& argument : projection->arguments) {
+                if (!self(self, argument)) {
+                    return false;
+                }
+            }
+            return true;
+        }
+        if (const auto* element = std::get_if<Element>(&current.node)) {
+            if (!whole_type(whole_type, element->domain)) {
+                return false;
+            }
+            for (const Term& argument : element->arguments) {
+                if (!self(self, argument)) {
+                    return false;
+                }
+            }
+            return true;
+        }
+        if (const auto* operation = std::get_if<FloatPrim>(&current.node)) {
+            if (!whole_type(whole_type, operation->type)) {
+                return false;
+            }
+            for (const Term& argument : operation->arguments) {
+                if (!self(self, argument)) {
+                    return false;
+                }
+            }
+            return true;
+        }
+        return false;
+    };
+    const auto whole_proposition = [&](auto&& self, const Proposition& current) -> bool {
+        const auto boxed = [&](const Box<Proposition>& box) -> bool {
+            const Proposition* held = box.get_if();
+            return held != nullptr && self(self, *held);
+        };
+        if (std::holds_alternative<Falsity>(current.node)) {
+            return true;
+        }
+        if (const auto* equality = std::get_if<Eq>(&current.node)) {
+            return whole_type(whole_type, equality->type) && whole_term(whole_term, equality->lhs) &&
+                   whole_term(whole_term, equality->rhs);
+        }
+        if (const auto* quantified = std::get_if<Forall>(&current.node)) {
+            return whole_type(whole_type, quantified->binder) && boxed(quantified->body);
+        }
+        if (const auto* existential = std::get_if<Exists>(&current.node)) {
+            return whole_type(whole_type, existential->binder) && boxed(existential->body);
+        }
+        if (const auto* implication = std::get_if<Implies>(&current.node)) {
+            return boxed(implication->premise) && boxed(implication->conclusion);
+        }
+        if (const auto* conjunction = std::get_if<And>(&current.node)) {
+            return boxed(conjunction->left) && boxed(conjunction->right);
+        }
+        if (const auto* disjunction = std::get_if<Or>(&current.node)) {
+            return boxed(disjunction->left) && boxed(disjunction->right);
+        }
+        return false;
+    };
+    const auto whole_certificate = [](auto&& self, const ArithmeticCertificate& current) -> bool {
+        const auto boxed = [&](const Box<ArithmeticCertificate>& box) -> bool {
+            const ArithmeticCertificate* held = box.get_if();
+            return held != nullptr && self(self, *held);
+        };
+        if (std::holds_alternative<FarkasSum>(current.node)) {
+            return true;
+        }
+        if (const auto* split = std::get_if<IntegerSplit>(&current.node)) {
+            return boxed(split->at_most_zero) && boxed(split->at_least_one);
+        }
+        if (const auto* cases = std::get_if<DisjunctionCases>(&current.node)) {
+            return boxed(cases->first) && boxed(cases->second);
+        }
+        return false;
+    };
+    const auto whole_proof = [&](auto&& self, const ProofTerm& current) -> bool {
+        const auto stated = [&](const Box<Proposition>& box) -> bool {
+            const Proposition* held = box.get_if();
+            return held != nullptr && whole_proposition(whole_proposition, *held);
+        };
+        const auto boxed = [&](const Box<ProofTerm>& box) -> bool {
+            const ProofTerm* held = box.get_if();
+            return held != nullptr && self(self, *held);
+        };
+        if (std::holds_alternative<Reflexivity>(current.node) || std::holds_alternative<Hypothesis>(current.node)) {
+            return true;
+        }
+        if (const auto* rule = std::get_if<ForallIntroduction>(&current.node)) {
+            return whole_type(whole_type, rule->binder) && boxed(rule->body);
+        }
+        if (const auto* rule = std::get_if<ForallElimination>(&current.node)) {
+            return stated(rule->quantified) && boxed(rule->evidence) && whole_term(whole_term, rule->argument);
+        }
+        if (const auto* rule = std::get_if<ImplicationIntroduction>(&current.node)) {
+            return stated(rule->premise) && boxed(rule->body);
+        }
+        if (const auto* rule = std::get_if<ImplicationElimination>(&current.node)) {
+            return stated(rule->implication) && boxed(rule->evidence) && boxed(rule->premise);
+        }
+        if (const auto* rule = std::get_if<ConjunctionIntroduction>(&current.node)) {
+            return boxed(rule->left) && boxed(rule->right);
+        }
+        if (const auto* rule = std::get_if<ConjunctionElimination>(&current.node)) {
+            return stated(rule->conjunction) && boxed(rule->evidence);
+        }
+        if (const auto* rule = std::get_if<DisjunctionIntroduction>(&current.node)) {
+            return boxed(rule->evidence);
+        }
+        if (const auto* rule = std::get_if<DisjunctionElimination>(&current.node)) {
+            return stated(rule->disjunction) && boxed(rule->evidence) && boxed(rule->left_case) &&
+                   boxed(rule->right_case);
+        }
+        if (const auto* rule = std::get_if<FalsityElimination>(&current.node)) {
+            return boxed(rule->evidence);
+        }
+        if (const auto* rule = std::get_if<UnsignedInduction>(&current.node)) {
+            return whole_type(whole_type, rule->binder) && boxed(rule->base) && boxed(rule->step);
+        }
+        if (const auto* rule = std::get_if<ExistentialIntroduction>(&current.node)) {
+            return whole_type(whole_type, rule->binder) && whole_term(whole_term, rule->witness) &&
+                   stated(rule->body) && boxed(rule->evidence);
+        }
+        if (const auto* rule = std::get_if<ExistentialElimination>(&current.node)) {
+            return stated(rule->existential) && boxed(rule->evidence) && boxed(rule->consequence);
+        }
+        if (const auto* rule = std::get_if<EqualityElimination>(&current.node)) {
+            return whole_type(whole_type, rule->type) && whole_term(whole_term, rule->lhs) &&
+                   whole_term(whole_term, rule->rhs) && stated(rule->motive) && boxed(rule->equality) &&
+                   boxed(rule->evidence);
+        }
+        if (const auto* rule = std::get_if<ConditionalElimination>(&current.node)) {
+            return whole_type(whole_type, rule->type) && whole_term(whole_term, rule->condition) &&
+                   whole_term(whole_term, rule->when_true) && whole_term(whole_term, rule->when_false) &&
+                   stated(rule->motive) && boxed(rule->true_case) && boxed(rule->false_case);
+        }
+        if (const auto* rule = std::get_if<LinearArithmetic>(&current.node)) {
+            for (const ArithmeticFact& fact : rule->facts) {
+                if (!whole_proposition(whole_proposition, fact.proposition) || !boxed(fact.evidence)) {
+                    return false;
+                }
+            }
+            return whole_certificate(whole_certificate, rule->certificate);
+        }
+        if (const auto* rule = std::get_if<FloatFact>(&current.node)) {
+            for (const Type& type : rule->types) {
+                if (!whole_type(whole_type, type)) {
+                    return false;
+                }
+            }
+            return true;
+        }
+        if (const auto* rule = std::get_if<IntFact>(&current.node)) {
+            for (const Type& type : rule->types) {
+                if (!whole_type(whole_type, type)) {
+                    return false;
+                }
+            }
+            return true;
+        }
+        return false;
+    };
+    if (!whole_proposition(whole_proposition, proposition)) {
+        return reject(RejectionKind::MalformedProposition, "proposition holds a valueless variant or an empty Box");
+    }
+    if (!whole_proof(whole_proof, proof)) {
+        return reject(RejectionKind::MalformedProofTerm, "proof term holds a valueless variant or an empty Box");
+    }
+
     FrameBuffer<Type> locals;
 
     if (auto well_formed = validate_proposition(context, locals, proposition, limits, 0); !well_formed) {
--- a/kernel/src/context.cpp
+++ b/kernel/src/context.cpp
@@ -414,6 +414,102 @@
                     "def#" + std::to_string(definition.id.value) + " is already defined");
     }
 
+    // A caller's object can be incomplete: an exception thrown while a variant
+    // is assigned leaves the variant valueless. Such an object is no type and
+    // no term, and reading it throws. The types and the body are therefore
+    // walked once before anything is checked. A walk returns whether every
+    // variant below holds one of its alternatives. It reads nothing it has
+    // not found present, allocates nothing and cannot throw.
+    const auto whole_type = [](auto&& self, const Type& current) -> bool {
+        if (std::holds_alternative<IntType>(current.node) || std::holds_alternative<FloatType>(current.node)) {
+            return true;
+        }
+        if (const auto* indexed = std::get_if<IndexedType>(&current.node)) {
+            for (const Type& element : indexed->element) {
+                if (!self(self, element)) {
+                    return false;
+                }
+            }
+            return true;
+        }
+        if (const auto* value = std::get_if<ValueType>(&current.node)) {
+            for (const Type& projection : value->projections) {
+                if (!self(self, projection)) {
+                    return false;
+                }
+            }
+            return true;
+        }
+        return false;
+    };
+    const auto whole_term = [&](auto&& self, const Term& current) -> bool {
+        if (std::holds_alternative<Var>(current.node) || std::holds_alternative<Literal>(current.node) ||
+            std::holds_alternative<FloatLiteral>(current.node)) {
+            return true;
+        }
+        if (const auto* call = std::get_if<Call>(&current.node)) {
+            for (const Term& argument : call->arguments) {
+                if (!self(self, argument)) {
+                    return false;
+                }
+            }
+            return true;
+        }
+        if (const auto* primitive = std::get_if<Prim>(&current.node)) {
+            for (const Term& argument : primitive->arguments) {
+                if (!self(self, argument)) {
+                    return false;
+                }
+            }
+            return true;
+        }
+        if (const auto* projection = std::get_if<Projection>(&current.node)) {
+            if (!whole_type(whole_type, projection->domain)) {
+                return false;
+            }
+            for (const Term& argument : projection->arguments) {
+                if (!self(self, argument)) {
+                    return false;
+                }
+            }
+            return true;
+        }
+        if (const auto* element = std::get_if<Element>(&current.node)) {
+            if (!whole_type(whole_type, element->domain)) {
+                return false;
+            }
+            for (const Term& argument : element->arguments) {
+                if (!self(self, argument)) {
+                    return false;
+                }
+            }
+            return true;
+        }
+        if (const auto* operation = std::get_if<FloatPrim>(&current.node)) {
+            if (!whole_type(whole_type, operation->type)) {
+                return false;
+            }
+            for (const Term& argument : operation->arguments) {
+                if (!self(self, argument)) {
+                    return false;
+                }
+            }
+            return true;
+        }
+        return false;
+    };
+    for (const Type& parameter : definition.parameters) {
+        if (!whole_type(whole_type, parameter)) {
+            return fail(CoreErrorKind::MalformedType, "definition holds a valueless type");
+        }
+    }
+    if (!whole_type(whole_type, definition.result)) {
+        return fail(CoreErrorKind::MalformedType, "definition holds a valueless type");
+    }
+    if (!whole_term(whole_term, definition.body)) {
+        return fail(CoreErrorKind::MalformedPrimitive, "definition body holds a valueless term or type");
+    }
+
     for (const Type& parameter : definition.parameters) {
         if (auto valid = validate_type(parameter); !valid) {
             return valid;
@@ -451,19 +547,25 @@
 }
 
 std::expected<Type, CoreError> type_of(const Context& context, std::span<const Type> locals, const Term& term,
-                                       const CoreLimits& limits) {
+                                       const CoreLimits& limits) try {
     if (limits.max_term_depth == std::numeric_limits<std::uint32_t>::max()) {
         return fail(CoreErrorKind::DepthLimitExceeded, "depth limit leaves no room for a checked successor");
     }
     return type_of_impl(context, locals, term, limits, 0);
+} catch (const std::bad_variant_access&) {
+    // The term, or a type it or a binder it names carries, is a variant that an
+    // exception left valueless. Nothing has been changed, so the call refuses.
+    return fail(CoreErrorKind::MalformedPrimitive, "term or local type holds a valueless variant");
 }
 
-std::expected<Term, CoreError> normalize(const Context& context, const Term& term, const CoreLimits& limits) {
+std::expected<Term, CoreError> normalize(const Context& context, const Term& term, const CoreLimits& limits) try {
     if (limits.max_term_depth == std::numeric_limits<std::uint32_t>::max()) {
         return fail(CoreErrorKind::DepthLimitExceeded, "depth limit leaves no room for a checked successor");
     }
     std::uint64_t steps = 0;
     return normalize_impl(context, term, limits, steps, 0);
+} catch (const std::bad_variant_access&) {
+    return fail(CoreErrorKind::MalformedPrimitive, "term holds a valueless variant");
 }
 
 std::string describe(const Context& context, const Term& term) {
```

## Alternatives

- **Convert the exception only** (`catch (const std::bad_variant_access&)` on
  `check` and `define`, as in part B). Two lines per entry point and no
  traversal. Rejected for the two entry points the refinement is stated
  about: the refusal would then be reached by unwinding out of the middle of
  validation with live `FrameBuffer`s, and proving it requires the whole
  typing and checking refinement again for objects that are not whole. With
  the guard a gap is refused before anything else runs, and every existing
  theorem about whole arguments applies to the continuation unchanged.
- **A walk bounded by `max_term_depth`.** It keeps the stack bound for
  hostile depth, but a whole object deeper than the bound would then be
  refused by the guard with a detail and, for evidence, possibly a kind
  other than the one validation gives it today, so "whole arguments get the
  same result" would no longer hold. An iterative walk needs a work list,
  hence storage and a new place where a request can fail.
- **One copy of the type and term walks.** `check` and `define` each carry
  them, textually identical, because the candidate is confined to two
  files and no header. Sharing them needs a declaration both files see: two
  functions in `context.hpp` (a public addition and a third pinned file), or
  an internal header (a 33rd pinned source, and one more `#include` line in
  each file, which moves every captured fragment of both files down by a
  line). This is an open decision.
- **One helper for the loops over arguments and over types**, in place of
  the loop in each alternative. It has to take the vector. A named lambda
  with a `const auto&` parameter is not elaborated by the source model,
  which needs the type of such a parameter stated
  (`formal/rocq/NativeCxxElaboration.v`, `parameter`), so no statement about
  the candidate text would hold. A `const std::vector<Term>&` parameter needs
  `#include <vector>` in `check.cpp`, which moves every captured fragment of
  that file down by a line.
- **A guard in `type_of` and `normalize`** in place of the handler. Uniform,
  and provable like A, but it walks the term and all local types on every
  call from inside `check`, and `type_of` would refuse a valueless binder
  type that the term does not name, which succeeds today.
- **Fail closed where the value is read** (`std::get_if` in place of the
  final `std::get` in `validate_proposition`, `check_under`, `is_supported`,
  `Checker::check`; a test before every `std::visit`). It touches at least
  five pinned files and every captured fragment in them.

## Limits

- The candidate was compiled for syntax only, and `clang-format` leaves it as
  it is. It was not built, linked, linted, run under the kernel tests, the
  sanitizers, the mutation suite or the native replay.
- The theorems are about part A. Part B is not modelled: the model's
  `std::visit` does not throw on a valueless variant. That the pinned text
  ends alike from a later counter, and so makes the same requests, is not a
  theorem.
- `describe` and the kernel's other public functions that take these
  objects (`shift`, `instantiate`, `refutes`, `arithmetic_system`, the float
  and integer row functions) keep "whole" as a precondition; `refutes` and
  `arithmetic_system` convert one of the two exceptions each.
- Only `check` and `Context::define` are endpoints of the native
  obligations, so only for them are statements about incomplete objects
  written.

## What the owner approves

1. Part A, `check`: the two new refusals (kinds and details above), that a
   gap anywhere in the goal or the evidence is now the refusal, the added
   traversal and its unbounded recursion depth on the caller's object.
2. Part A, `Context::define`: the two new refusals after the duplicate test,
   with `MalformedPrimitive` as the kind for a body that is not whole.
3. Part B, `type_of` and `normalize`: the conversion of
   `std::bad_variant_access` into `MalformedPrimitive`. Separable.
4. The repetition of the type and term walks in the two files, or one of
   the two ways to share them.
5. The consequences for the pin: new blobs for two files, four capture
   ranges, regenerated `NativeKernelText.v`, and the proofs listed above to
   be extended by the guard prefix. A kernel version change and the
   `docs/KERNEL.md` and `docs/TRUST.md` text are the coordinator's.
